/* Exact complement counts for small total domination polynomials.
   See PROOF.md for the reduction and the conditions at each search node. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_ORDER = 14, DIGIT_BITS = 12, WORDS = 32 };
typedef uint16_t Mask;
typedef unsigned __int128 Packed;
typedef struct { int first, last, length; } Shape;
typedef struct { uint64_t bits[2][WORDS]; int count[2]; } Layers;

static int order, junctions, type_count, piece_count;
static Mask universe, rows[MAX_ORDER], pair_graph[MAX_ORDER];
static unsigned signature[MAX_ORDER];
static Shape types[MAX_ORDER * MAX_ORDER * MAX_ORDER], pieces[MAX_ORDER];
static Packed isolated[MAX_ORDER + 1], matching[MAX_ORDER / 2 + 1];
static const Packed x = (Packed)1 << DIGIT_BITS;
static int8_t loss_cache[1 << MAX_ORDER];
static uint64_t supersets[1 << MAX_ORDER][2][WORDS], rank_mask[2][WORDS];
static int layer_words[2];

static bool all_labels, audit, all_edges, edges14, two_forced, marked13;
static int mode;
static uint64_t shapes, label_shapes, early_checks, marked_checks, double_checks, eligible;
static uint64_t pair_candidates;
static uint64_t sorted_candidates, budget_candidates, search_roots, search_nodes;
static uint64_t partial_cuts, verified_leaves, high_drops, exact_checks, blocked;
static uint64_t rank5_possible;
static uint64_t candidates_by_pairs[MAX_ORDER + 1];

static unsigned bit(int v) { return 1u << v; }
static int first(Mask s) { return __builtin_ctz((unsigned)s); }
static int size(Mask s) { return __builtin_popcount((unsigned)s); }

static void fail(const char *message)
{
    fprintf(stderr, "%s (order %d, junctions %d)\n", message, order, junctions);
    for (int i = 0; i < piece_count; ++i)
        fprintf(stderr, "  shape %d %d %d\n", pieces[i].first, pieces[i].last,
                pieces[i].length);
    for (int v = 0; v < order; ++v)
        fprintf(stderr, "  row %d = %04x\n", v, (unsigned)rows[v]);
    exit(EXIT_FAILURE);
}

static int coefficient(Packed value, int rank)
{
    return (int)((value >> (DIGIT_BITS * rank)) & ((1u << DIGIT_BITS) - 1));
}

static Packed independent_sets(Mask vertices)
{
    int branch_vertex = -1;
    int max_degree = 1;
    Mask nonisolated = 0;
    for (Mask rest = vertices; rest; rest &= rest - 1) {
        int v = first(rest);
        int degree = size(pair_graph[v] & vertices);
        if (degree) nonisolated |= bit(v);
        if (degree > max_degree) {
            max_degree = degree;
            branch_vertex = v;
        }
    }
    Packed free_factor = isolated[size(vertices ^ nonisolated)];
    if (branch_vertex < 0) return free_factor * matching[size(nonisolated) / 2];

    Mask rest = nonisolated ^ bit(branch_vertex);
    Packed omit = independent_sets(rest);
    Packed include = independent_sets(rest & ~pair_graph[branch_vertex]);
    return free_factor * (omit + x * include);
}

static bool add_pair(Mask pair)
{
    int a = first(pair);
    Mask b = pair ^ bit(a);
    if (size(b) != 1) fail("Invalid pair");
    if (pair_graph[a] & b) return false;
    pair_graph[a] |= b;
    pair_graph[first(b)] |= bit(a);
    return true;
}

static void remove_pair(Mask pair)
{
    int a = first(pair);
    Mask b = pair ^ bit(a);
    pair_graph[a] ^= b;
    pair_graph[first(b)] ^= bit(a);
}

static void count_subsets(Mask ground, const Mask *forbidden, int count, int *ranks)
{
    memset(ranks, 0, (MAX_ORDER + 1) * sizeof(*ranks));
    for (Mask set = ground; ; set = (set - 1) & ground) {
        int i = 0;
        while (i < count && (forbidden[i] & set) != forbidden[i]) ++i;
        if (i == count) ++ranks[size(set)];
        if (set == 0) break;
    }
}

static void check_pair_counts(Packed value, const Mask *pairs, int count)
{
    int counts[MAX_ORDER + 1];
    count_subsets(universe, pairs, count, counts);
    for (int r = 0; r <= 7; ++r)
        if (counts[r] != coefficient(value, r)) fail("Pair count mismatch");
}

static void check_marked_counts(Packed value, Mask one, Mask two)
{
    Mask forbidden[MAX_ORDER];
    int count = order - junctions;
    memcpy(forbidden, rows + junctions, (size_t)count * sizeof(Mask));
    forbidden[count++] = one;
    if (two) forbidden[count++] = two;
    check_pair_counts(value, forbidden, count);
}

static void check_order12_certificate(Packed value, int larger)
{
    int c3 = coefficient(value, 3);
    if (c3 > 127 && coefficient(value, 4) - c3 < 8 * larger)
        fail("Order-12 pair certificate failed");
}

/* All rank-four and rank-five sets that contain row have bits in this table. */
static void initialise_layers(void)
{
    int counts[2] = {0};
    for (Mask set = 0; set <= universe; ++set) {
        int k = size(set) - 4;
        if (k < 0 || k > 1) continue;
        int index = counts[k]++;
        uint64_t flag = UINT64_C(1) << (index % 64);
        rank_mask[k][index / 64] |= flag;
        for (Mask sub = set; ; sub = (sub - 1) & set) {
            supersets[sub][k][index / 64] |= flag;
            if (sub == 0) break;
        }
    }
    for (int k = 0; k < 2; ++k) layer_words[k] = (counts[k] + 63) / 64;
}

static void remove_row(Layers *out, const Layers *in, Mask row)
{
    for (int k = 0; k < 2; ++k) {
        out->count[k] = in->count[k];
        for (int w = 0; w < layer_words[k]; ++w) {
            uint64_t before = in->bits[k][w];
            uint64_t removed = before & supersets[row][k][w];
            out->bits[k][w] = before ^ removed;
            out->count[k] -= __builtin_popcountll(removed);
        }
    }
}

static Layers pair_layers(void)
{
    Layers layers = {0};
    for (int k = 0; k < 2; ++k) {
        for (int w = 0; w < layer_words[k]; ++w) {
            uint64_t good = rank_mask[k][w];
            for (int v = junctions; v < order; ++v) good &= ~supersets[rows[v]][k][w];
            layers.bits[k][w] = good;
            layers.count[k] += __builtin_popcountll(good);
        }
    }
    return layers;
}

/* Upper bound on the loss in c5-c4 from this row, after the pairs and
   after any other forbidden sets. The link of a triple gives a graph. */
static int row_loss_cap(Mask row)
{
    if (loss_cache[row] >= 0) return loss_cache[row];
    int degree = size(row);
    if (degree < 3 || degree > 5) return loss_cache[row] = 0;
    Mask unavailable = row;
    for (Mask rest = row; rest; rest &= rest - 1) {
        Mask neighbors = pair_graph[first(rest)];
        if (neighbors & row) return loss_cache[row] = 0;
        unavailable |= neighbors;
    }
    if (degree == 5) return loss_cache[row] = 1;
    Mask available = universe & ~unavailable;
    if (degree == 4) {
        int loss = size(available) - 1;
        return loss_cache[row] = loss > 0 ? loss : 0;
    }
    int loss = 0;
    while (available) {
        Mask component = bit(first(available));
        Mask frontier = component;
        int twice_edges = 0;
        while (frontier) {
            int v = first(frontier);
            frontier ^= bit(v);
            Mask neighbors = available & ~(pair_graph[v] | bit(v));
            twice_edges += size(neighbors);
            frontier |= neighbors & ~component;
            component |= neighbors;
        }
        int excess = twice_edges / 2 - size(component);
        if (excess > 0) loss += excess;
        available ^= component;
    }
    return loss_cache[row] = loss;
}

static int max_row_loss(int vertex, int next)
{
    Mask required = rows[vertex];
    int fixed_size = size(required);
    if (fixed_size > 5) return 0;
    Mask undecided = (bit(junctions) - bit(next)) & ~bit(vertex);
    int maximum = 0;
    for (Mask extra = undecided; ; extra = (extra - 1) & undecided) {
        int degree = size(extra) + fixed_size;
        if (3 <= degree && degree <= 5) {
            int loss = row_loss_cap(required | extra);
            if (loss > maximum) maximum = loss;
        }
        if (extra == 0) break;
    }
    return maximum;
}

static void check_completion(const Layers *layers)
{
    ++verified_leaves;
    if (layers->count[1] >= layers->count[0] || layers->count[0] <= 463)
        fail("Unexpected direct search result");
    ++high_drops;
    if (layers->count[1] <= 462) return;
    int counts[MAX_ORDER + 1];
    count_subsets(universe, rows, order, counts);
    ++exact_checks;
    if (counts[4] != layers->count[0] || counts[5] != layers->count[1])
        fail("Rank bitset mismatch");
    if (counts[6] > counts[5] || (order == 14 && counts[7] > counts[6]))
        fail("Found a valley after a rank-four drop");
    ++blocked;
}

static void search_edges(int vertex, const Layers *layers, const int *caps)
{
    ++search_nodes;
    if (audit && (search_nodes <= 8 || search_nodes % 1021 == 0)) {
        Mask forbidden[MAX_ORDER];
        int ranks[MAX_ORDER + 1];
        memcpy(forbidden, rows, (size_t)vertex * sizeof(Mask));
        memcpy(forbidden + vertex, rows + junctions,
               (size_t)(order - junctions) * sizeof(Mask));
        count_subsets(universe, forbidden, vertex + order - junctions, ranks);
        if (ranks[4] != layers->count[0] || ranks[5] != layers->count[1])
            fail("Partial rank bitset mismatch");
    }
    if (vertex == junctions) {
        check_completion(layers);
        return;
    }
    Mask required = rows[vertex];
    Mask optional = bit(junctions) - bit(vertex + 1);
    int gap = layers->count[1] - layers->count[0];
    int remaining_bound = 0;
    int budget_multiplier = order == 13 ? 3 : 4;
    for (int v = vertex + 1; v < junctions; ++v) remaining_bound += caps[v];
    Mask predecessors[MAX_ORDER] = {0};
    if (!all_edges) {
        for (int v = vertex + 1; v < junctions; ++v) {
            for (int u = v - 1; u > vertex; --u) {
                if (rows[u] != rows[v]) continue;
                predecessors[v] = bit(u);
                break;
            }
        }
    }

    for (Mask extra = optional; ; extra = (extra - 1) & optional) {
        Mask needed = 0;
        for (Mask rest = extra; rest; rest &= rest - 1)
            needed |= predecessors[first(rest)];
        Mask row = required | extra;
        int degree = size(row);
        if (!(needed & ~extra) && degree >= 3 &&
            row_loss_cap(row) + remaining_bound > gap) {
            Layers next;
            if (degree <= 5) remove_row(&next, layers, row);
            else next = *layers;
            int next_gap = next.count[1] - next.count[0];
            if (next.count[0] > 463 && remaining_bound > next_gap &&
                budget_multiplier * (next.count[0] - 464) +
                    5 * (junctions - vertex - 1) > next_gap) {
                rows[vertex] = row;
                for (Mask rest = extra; rest; rest &= rest - 1)
                    rows[first(rest)] |= bit(vertex);
                int next_caps[MAX_ORDER] = {0};
                int bound = 0;
                for (int v = vertex + 1; v < junctions; ++v) {
                    next_caps[v] = max_row_loss(v, vertex + 1);
                    bound += next_caps[v];
                }
                if (bound > next_gap) search_edges(vertex + 1, &next, next_caps);
                for (Mask rest = extra; rest; rest &= rest - 1)
                    rows[first(rest)] ^= bit(vertex);
            } else {
                ++partial_cuts;
            }
        }
        if (extra == 0) break;
    }
    rows[vertex] = required;
}

static bool sorted_signatures(void)
{
    for (int v = 1; v < junctions; ++v)
        if (signature[v - 1] < signature[v]) return false;
    return true;
}

static bool initial_caps(int caps[MAX_ORDER], int gap)
{
    memset(loss_cache, -1, (size_t)1 << order);
    int bound = 0;
    for (int v = 0; v < junctions; ++v) {
        caps[v] = max_row_loss(v, 0);
        bound += caps[v];
    }
    return gap < bound;
}

static void check_two_marks(int pairs)
{
    if (pairs < 7 || junctions < 3) return;
    Mask marks[MAX_ORDER * MAX_ORDER];
    int count = 0;
    for (int a = 0; a < junctions; ++a) {
        for (int b = a + 1; b < junctions; ++b) {
            if (!(pair_graph[a] & bit(b))) marks[count++] = bit(a) | bit(b);
        }
    }
    for (int i = 0; i < count; ++i) {
        add_pair(marks[i]);
        for (int k = i + 1; k < count; ++k) {
            add_pair(marks[k]);
            ++double_checks;
            Packed value = independent_sets(universe);
            check_order12_certificate(value, junctions - size(marks[i] | marks[k]));
            if (audit && double_checks % 4001 == 0)
                check_marked_counts(value, marks[i], marks[k]);
            remove_pair(marks[k]);
        }
        remove_pair(marks[i]);
    }
}

static void check_shape(void)
{
    ++shapes;
    memset(pair_graph, 0, sizeof(pair_graph));
    int pairs = 0;
    for (int v = junctions; v < order; ++v)
        if (add_pair(rows[v])) ++pairs;
    Packed value = independent_sets(universe);
    if (audit && (shapes <= 32 || shapes % 257 == 0))
        check_pair_counts(value, rows + junctions, order - junctions);

    if (mode == 12) {
        if (junctions <= 3) {
            ++early_checks;
            check_order12_certificate(value, junctions);
        }
        if (pairs >= 8 && junctions >= 2) {
            for (int a = 0; a < junctions; ++a) {
                for (int b = a + 1; b < junctions; ++b) {
                    Mask extra = bit(a) | bit(b);
                    if (!add_pair(extra)) continue;
                    ++marked_checks;
                    Packed marked = independent_sets(universe);
                    check_order12_certificate(marked, junctions - 2);
                    if (audit && marked_checks % 251 == 0)
                        check_marked_counts(marked, extra, 0);
                    remove_pair(extra);
                }
            }
        }
        if (two_forced) check_two_marks(pairs);
        return;
    }

    if (marked13) {
        Mask extra = bit(0) | bit(1);
        if (pairs == 11 && add_pair(extra)) {
            ++marked_checks;
            Packed marked = independent_sets(universe);
            if (coefficient(marked, 4) < coefficient(marked, 3))
                fail("Marked rank-three certificate failed");
            if (audit) check_marked_counts(marked, extra, 0);
            remove_pair(extra);
        }
        return;
    }

    if ((mode == 13 && junctions <= 1) || (mode == 14 && junctions == 0)) {
        ++early_checks;
        if (coefficient(value, 4) - coefficient(value, 3) <
            (order - 4) * junctions) fail("Rank-three drop bound failed");
    }
    int c4 = coefficient(value, 4);
    int gap = coefficient(value, 5) - c4;
    if (mode == 14) {
        if (pairs == 0 && coefficient(value, 6) - coefficient(value, 5) <
            110 * junctions) ++rank5_possible;
        if (c4 > 463 && gap < 44 * junctions) {
            ++pair_candidates;
            ++candidates_by_pairs[pairs];
            if (!all_labels && !sorted_signatures()) return;
            ++sorted_candidates;
            if (gap >= 4 * (c4 - 464) + 5 * junctions) return;
            ++budget_candidates;
            int caps[MAX_ORDER] = {0};
            if (initial_caps(caps, gap)) {
                ++search_roots;
                if (edges14) {
                    Layers layers = pair_layers();
                    if (layers.count[0] != c4 || layers.count[1] - c4 != gap)
                        fail("Initial rank bitset mismatch");
                    search_edges(0, &layers, caps);
                }
            }
        }
        return;
    }

    /* The analytic bounds leave only three distinct pairs and j = 9 or 10. */
    if (junctions < 9) return;
    bool sorted = sorted_signatures();
    if (sorted) ++label_shapes;
    if (pairs != 3) return;
    ++eligible;
    if (c4 <= 463 || gap >= 32 * junctions) return;
    ++pair_candidates;
    ++candidates_by_pairs[pairs];
    if (!all_labels && !sorted) return;
    ++sorted_candidates;
    if (gap >= 3 * (c4 - 464) + 5 * junctions) return;
    ++budget_candidates;
    int caps[MAX_ORDER] = {0};
    if (!initial_caps(caps, gap)) return;
    ++search_roots;
    Layers layers = pair_layers();
    if (layers.count[0] != c4 || layers.count[1] - c4 != gap)
        fail("Initial rank bitset mismatch");
    search_edges(0, &layers, caps);
}

static void enumerate_shapes(int start, int next_vertex)
{
    if (next_vertex == order) {
        check_shape();
        return;
    }
    for (int i = start; i < type_count; ++i) {
        Shape s = types[i];
        int end = next_vertex + s.length;
        if (end > order) break;
        pieces[piece_count++] = s;
        for (int v = next_vertex; v < end; ++v) {
            int a = v - 1, b = v + 1;
            if (v == next_vertex) a = s.first < 0 ? end - 1 : s.first;
            if (v == end - 1) b = s.last < 0 ? next_vertex : s.last;
            rows[v] = bit(a) | bit(b);
        }
        if (s.first >= 0) {
            rows[s.first] |= bit(next_vertex);
            rows[s.last] |= bit(end - 1);
            unsigned weight = (unsigned)(s.length * s.length);
            signature[s.first] += weight;
            signature[s.last] += weight;
        }
        enumerate_shapes(i, end);
        if (s.first >= 0) {
            rows[s.first] ^= bit(next_vertex);
            rows[s.last] ^= bit(end - 1);
            unsigned weight = (unsigned)(s.length * s.length);
            signature[s.first] -= weight;
            signature[s.last] -= weight;
        }
        --piece_count;
    }
}

static void report_shapes(void)
{
    printf("q=%d j=%d shapes=%" PRIu64 " early=%" PRIu64 " marked=%" PRIu64,
           order, junctions, shapes, early_checks, marked_checks);
    if (two_forced) printf(" double=%" PRIu64, double_checks);
    if (mode == 13 && !marked13)
        printf(" label_shapes=%" PRIu64 " eligible=%" PRIu64 " pair=%" PRIu64
               " sorted=%" PRIu64 " budget=%" PRIu64
               " roots=%" PRIu64 " nodes=%" PRIu64 " cuts=%" PRIu64
               " leaves=%" PRIu64 " high_drops=%" PRIu64 " exact=%" PRIu64,
               label_shapes, eligible, pair_candidates, sorted_candidates,
               budget_candidates, search_roots,
               search_nodes, partial_cuts, verified_leaves, high_drops, exact_checks);
    if (mode == 14)
        printf(" pair=%" PRIu64 " sorted=%" PRIu64 " budget=%" PRIu64
               " roots=%" PRIu64 " p0_rank5=%" PRIu64 " nodes=%" PRIu64
               " leaves=%" PRIu64 " exact=%" PRIu64 " no_rise=%" PRIu64,
               pair_candidates, sorted_candidates, budget_candidates, search_roots,
               rank5_possible, search_nodes, verified_leaves, exact_checks, blocked);
    for (int p = 0; p <= order; ++p)
        if (candidates_by_pairs[p])
            printf(" p%d=%" PRIu64, p, candidates_by_pairs[p]);
    putchar('\n');
    fflush(stdout);
}

static void run_shapes(int q, int max_j)
{
    order = q;
    universe = bit(order) - 1;
    if ((mode == 13 && !marked13) || edges14) initialise_layers();
    for (junctions = 0; junctions <= max_j; ++junctions) {
        if (marked13 && junctions != 2) continue;
        if (mode == 13 && !marked13 && 1 < junctions && junctions < 9) continue;
        type_count = 0;
        shapes = label_shapes = early_checks = marked_checks = double_checks = 0;
        eligible = pair_candidates = 0;
        sorted_candidates = budget_candidates = search_roots = search_nodes = 0;
        partial_cuts = verified_leaves = high_drops = exact_checks = blocked = 0;
        rank5_possible = 0;
        memset(candidates_by_pairs, 0, sizeof(candidates_by_pairs));
        memset(rows, 0, sizeof(rows));
        memset(signature, 0, sizeof(signature));
        for (int k = 1; k <= order - junctions; ++k) {
            if (k >= 3) types[type_count++] = (Shape){-1, -1, k};
            for (int a = 0; a < junctions; ++a)
                for (int b = a; b < junctions; ++b)
                    if (a != b || k >= 2) types[type_count++] = (Shape){a, b, k};
        }
        enumerate_shapes(0, junctions);
        report_shapes();
    }
}

static void read_graph6(const char *line)
{
    order = (unsigned char)line[0] - 63;
    if (order < 1 || order > MAX_ORDER) fail("Unsupported graph6 order");
    int edges = order * (order - 1) / 2;
    int bytes = (edges + 5) / 6;
    if (strcspn(line, "\r\n") != (size_t)(1 + bytes)) fail("Bad graph6 length");
    memset(rows, 0, sizeof(rows));
    int index = 0;
    for (int b = 1; b < order; ++b) {
        for (int a = 0; a < b; ++a, ++index) {
            int byte = (unsigned char)line[1 + index / 6] - 63;
            if (byte < 0 || byte > 63) fail("Bad graph6 byte");
            if (byte & (1 << (5 - index % 6))) {
                rows[a] |= bit(b);
                rows[b] |= bit(a);
            }
        }
    }
}

static void brute_graphs(void)
{
    char line[128];
    uint64_t tested = 0;
    while (fgets(line, sizeof(line), stdin)) {
        read_graph6(line);
        Mask full = bit(order) - 1, forced = 0;
        int direct[MAX_ORDER + 1], reduced[MAX_ORDER + 1];
        for (int v = 0; v < order; ++v)
            if (size(rows[v]) == 1) forced |= rows[v];

        /* Count total dominating sets directly, then reverse the ranks. */
        memset(direct, 0, sizeof(direct));
        for (Mask set = 0; set <= full; ++set) {
            int v = 0;
            while (v < order && (set & rows[v])) ++v;
            if (v == order) ++direct[order - size(set)];
        }
        Mask forbidden[MAX_ORDER];
        int count = 0;
        for (int v = 0; v < order; ++v)
            if (!(rows[v] & forced)) forbidden[count++] = rows[v];
        count_subsets(full & ~forced, forbidden, count, reduced);
        bool falling = false;
        for (int r = 0; r <= order; ++r) {
            if (direct[r] != reduced[r]) fail("Forced complement count mismatch");
            if (r > 0 && direct[r] > direct[r - 1] && falling) {
                fputs(line, stderr);
                fail("Brute-force valley");
            }
            if (r > 0 && direct[r] < direct[r - 1]) falling = true;
        }
        ++tested;
    }
    if (ferror(stdin)) fail("Graph6 input error");
    printf("Brute-force graphs checked: %" PRIu64 "\n", tested);
}

int main(int argc, char **argv)
{
    if (argc == 2 && strcmp(argv[1], "brute") == 0) {
        brute_graphs();
        return EXIT_SUCCESS;
    }
    if (argc < 2) {
        fprintf(stderr, "Usage: %s {12|13|14|brute} [audit] [all-labels] [all-edges]\n"
                "       [edges14 | two-forced | marked13]\n", argv[0]);
        return EXIT_FAILURE;
    }
    mode = atoi(argv[1]);
    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "audit") == 0) audit = true;
        else if (strcmp(argv[i], "all-labels") == 0) all_labels = true;
        else if (strcmp(argv[i], "all-edges") == 0) all_edges = true;
        else if (strcmp(argv[i], "edges14") == 0) edges14 = true;
        else if (strcmp(argv[i], "two-forced") == 0) two_forced = true;
        else if (strcmp(argv[i], "marked13") == 0) marked13 = true;
        else fail("Unrecognized option");
    }
    Packed keep = ((Packed)1 << (8 * DIGIT_BITS)) - 1;
    isolated[0] = matching[0] = 1;
    for (int i = 1; i <= MAX_ORDER; ++i)
        isolated[i] = (isolated[i - 1] * (1 + x)) & keep;
    for (int i = 1; i <= MAX_ORDER / 2; ++i)
        matching[i] = (matching[i - 1] * (1 + 2 * x)) & keep;
    if (edges14 && mode != 14) fail("edges14 requires mode 14");
    if (two_forced && mode != 12) fail("two-forced requires mode 12");
    if (marked13 && mode != 13) fail("marked13 requires mode 13");
    if (mode == 12) run_shapes(12, two_forced ? 5 : 4);
    else if (mode == 13) run_shapes(13, marked13 ? 2 : 10);
    else if (mode == 14) run_shapes(14, 14);
    else fail("Unrecognized mode");
    printf("Completed mode %d%s\n", mode, audit ? " with audit" : "");
    return EXIT_SUCCESS;
}
