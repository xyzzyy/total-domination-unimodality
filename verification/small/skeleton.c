/* Generate all graphs of order 12 with at least seven degree-two
   vertices and minimum degree two. Junction labels can repeat an
   isomorphism class. */
#include "gtools.h"

#include <inttypes.h>

enum { ORDER = 12, MAX_JUNCTIONS = 5, MAX_PAIRS = 15 };

void check_graph(FILE *, graph *, int);
void report(nauty_counter, double);

static graph adjacency[ORDER];
static int degree[MAX_JUNCTIONS];
static int first_endpoint[MAX_PAIRS];
static int last_endpoint[MAX_PAIRS];
static int junctions;
static int pair_count;
static nauty_counter generated;

static void set_edge(int a, int b)
{
    adjacency[a] |= bit[b];
    adjacency[b] |= bit[a];
}

static void clear_edge(int a, int b)
{
    adjacency[a] &= ~bit[b];
    adjacency[b] &= ~bit[a];
}

static void cycles(int next_vertex, int min_length)
{
    if (next_vertex == ORDER) {
        ++generated;
        check_graph(stdout, adjacency, ORDER);
        return;
    }

    for (int length = min_length; next_vertex + length <= ORDER; ++length) {
        for (int offset = 0; offset < length; ++offset) {
            set_edge(next_vertex + offset, next_vertex + (offset + 1) % length);
        }
        cycles(next_vertex + length, length);
        for (int offset = 0; offset < length; ++offset) {
            clear_edge(next_vertex + offset, next_vertex + (offset + 1) % length);
        }
    }
}

static void paths(int pair, int min_internal, int next_vertex)
{
    if (pair == pair_count) {
        for (int v = 0; v < junctions; ++v) {
            if (degree[v] < 3) return;
        }
        cycles(next_vertex, 3);
        return;
    }

    /* Finish this endpoint pair, or add another path of no smaller length. */
    paths(pair + 1, 1, next_vertex);
    int a = first_endpoint[pair];
    int b = last_endpoint[pair];
    if (a == b && min_internal == 1) min_internal = 2;

    for (int internal = min_internal; next_vertex + internal <= ORDER; ++internal) {
        set_edge(a, next_vertex);
        for (int offset = 1; offset < internal; ++offset) {
            set_edge(next_vertex + offset - 1, next_vertex + offset);
        }
        set_edge(next_vertex + internal - 1, b);
        ++degree[a];
        ++degree[b];

        paths(pair, internal, next_vertex + internal);

        --degree[a];
        --degree[b];
        clear_edge(a, next_vertex);
        for (int offset = 1; offset < internal; ++offset) {
            clear_edge(next_vertex + offset - 1, next_vertex + offset);
        }
        clear_edge(next_vertex + internal - 1, b);
    }
}

static void direct_edges(int pair)
{
    if (pair == pair_count) {
        paths(0, 1, junctions);
        return;
    }

    direct_edges(pair + 1);
    int a = first_endpoint[pair];
    int b = last_endpoint[pair];
    if (a == b) return;

    set_edge(a, b);
    ++degree[a];
    ++degree[b];
    direct_edges(pair + 1);
    --degree[a];
    --degree[b];
    clear_edge(a, b);
}

int main(void)
{
    double start = CPUTIME;
    for (junctions = 0; junctions <= MAX_JUNCTIONS; ++junctions) {
        pair_count = 0;
        for (int a = 0; a < junctions; ++a) {
            for (int b = a; b < junctions; ++b) {
                first_endpoint[pair_count] = a;
                last_endpoint[pair_count] = b;
                ++pair_count;
            }
        }
        direct_edges(0);
    }

    report(generated, CPUTIME - start);
    return 0;
}
