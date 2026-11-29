/* Count total dominating sets in the graphs emitted by nauty geng. */
#include "gtools.h"

#include <inttypes.h>
#include <stdint.h>

enum { MAX_VERTICES = 12, MAX_MASKS = 1 << MAX_VERTICES,
       MAX_WORDS = MAX_MASKS / 64 };

static uint64_t supersets[MAX_MASKS][MAX_WORDS];
static uint64_t ranks[MAX_VERTICES + 1][MAX_WORDS];
static unsigned choose[MAX_VERTICES + 1][MAX_VERTICES + 1];
static uint64_t tested;
static uint64_t bounded;
static unsigned subset_count;
static unsigned word_count;
static int full_check;

static void initialise(int n)
{
    subset_count = 1u << n;
    word_count = (subset_count + 63) / 64;
    full_check = getenv("FULL_CHECK") != NULL;

    for (unsigned mask = 0; mask < subset_count; ++mask) {
        uint64_t bit = UINT64_C(1) << (mask % 64);
        unsigned word = mask / 64;
        ranks[__builtin_popcount(mask)][word] |= bit;
        for (unsigned sub = mask; ; sub = (sub - 1) & mask) {
            supersets[sub][word] |= bit;
            if (sub == 0) break;
        }
    }
    for (int i = 0; i <= n; ++i) {
        choose[i][0] = 1;
        for (int j = 1; j <= i; ++j) {
            choose[i][j] = choose[i-1][j-1] + choose[i-1][j];
        }
    }
}

/* A complement of size r is invalid only if it contains a neighborhood.
   A union bound proves the stable prefix of the complement coefficients
   without enumerating subsets.  The Boolean lattice proves the decline
   from rank floor(n/2), so one untested comparison may join those ranges. */
static int certify_by_degrees(const unsigned *degrees, int n)
{
    for (int r = n / 2 - 1; r >= 1; --r) {
        int loss = 0;
        for (int v = 0; v < n; ++v) {
            unsigned d = degrees[v];
            if (d <= (unsigned)r) loss += choose[n-d][r-d];
        }
        if (loss > (int)(choose[n][r] - choose[n][r-1])) return 0;
    }
    return 1;
}

static int count_and_check(const unsigned *neighborhoods, int n,
                           unsigned *coefficients)
{
    uint64_t invalid[MAX_WORDS] = {0};

    for (int v = 0; v < n; ++v) {
        const uint64_t *new_invalid = supersets[neighborhoods[v]];
        for (unsigned word = 0; word < word_count; ++word) {
            invalid[word] |= new_invalid[word];
        }
    }

    int decreasing = 0;
    unsigned previous = 0;
    for (int r = 0; r <= n; ++r) {
        unsigned count = 0;
        for (unsigned word = 0; word < word_count; ++word) {
            count += __builtin_popcountll(ranks[r][word] & ~invalid[word]);
        }
        coefficients[n-r] = count;
        if (decreasing && count > previous) return 0;
        if (count < previous) decreasing = 1;
        previous = count;
    }
    return 1;
}

void check_graph(FILE *out, graph *adjacency, int n)
{
    unsigned degrees[MAX_VERTICES];
    unsigned neighborhoods[MAX_VERTICES];
    unsigned coefficients[MAX_VERTICES + 1];

    if (n > MAX_VERTICES || n < 2) abort();
    if (tested++ == 0) initialise(n);

    for (int v = 0; v < n; ++v) {
        degrees[v] = POPCOUNT(adjacency[v]);
        if (degrees[v] == 0) abort();
    }
    if (!full_check && certify_by_degrees(degrees, n)) {
        ++bounded;
        return;
    }

    for (int v = 0; v < n; ++v) {
        /* A nauty set stores vertex zero in the most significant bit.
           Reversal permutes vertex labels, which leaves all ranks intact. */
        neighborhoods[v] = (unsigned)(adjacency[v] >> (WORDSIZE - n));
    }
    if (!count_and_check(neighborhoods, n, coefficients)) {
        writeg6(out, adjacency, 1, n);
        fflush(out);
        fprintf(stderr, "Valley found in graph %" PRIu64 "\n", tested);
        exit(1);
    }
}

void report(nauty_counter total, double seconds)
{
    if (total != tested) abort();
    printf("%" PRIu64 " graphs checked (%" PRIu64 " by degree bound, "
           "%" PRIu64 " by full coefficient count), %.2f CPU s\n",
           tested, bounded, tested - bounded, seconds);
}
