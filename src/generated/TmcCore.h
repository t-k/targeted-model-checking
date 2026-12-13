/* Generated from proof/TmcCore.fst by KaRaMeL. */


#ifndef TmcCore_H
#define TmcCore_H

#include <stdint.h>
#include <stdbool.h>

static inline bool
TmcCore_combine(
  uint64_t call,
  uint64_t other,
  uint64_t workers,
  uint64_t before,
  uint64_t after
)
{
  return !(call == 0ULL) && call == other && workers == 1ULL && before == after;
}

static inline bool TmcCore_later(uint32_t previous, uint32_t current, uint64_t parked)
{
  return parked == 0ULL && previous < current;
}

static inline bool
TmcCore_forward(bool same, uint32_t written, uint32_t requested, bool stored, bool loaded)
{
  return same && written == requested && stored == loaded;
}

static inline bool TmcCore_separate(uint64_t a, uint64_t n, uint64_t b, uint64_t m)
{
  return a < b ? n <= b - a : b < a ? m <= a - b : n == 0ULL || m == 0ULL;
}

static inline uint32_t TmcCore_receipt(bool pass, bool hit, bool known, bool commit)
{
  return pass == hit ? 0U : hit ? known ? 1U : 0U : commit ? 2U : 1U;
}

static inline bool
TmcCore_access(
  uint32_t off,
  uint32_t lo,
  uint32_t hi,
  uint32_t width,
  uint64_t size,
  uint32_t align,
  uint32_t available,
  bool live,
  bool write,
  bool readonly
)
{
  uint64_t finish = (uint64_t)off + (uint64_t)width;
  bool aligned = align == 0U || (off & align - 1U) == 0U;
  return
    live && !(write && readonly) && lo <= off && finish <= (uint64_t)hi && finish <= size &&
      align <= available
    && aligned;
}

static inline uint32_t
TmcCore_interval(uint64_t a, uint64_t b, uint64_t c, uint64_t d, bool strict)
{
  return strict ? b < c ? 1U : d <= a ? 2U : 0U : b <= c ? 1U : d < a ? 2U : 0U;
}

static inline bool TmcCore_prefix(uint64_t old_size, uint64_t new_size)
{
  return new_size <= old_size;
}

static inline uint32_t TmcCore_tail(uint32_t available, uint32_t stride)
{
  return stride == 0U ? 0U : available - available % stride;
}

static inline uint32_t
TmcCore_arm(bool same_loop, bool header, bool back, bool at_end, bool straight, bool hazard)
{
  return !same_loop || header || back ? 0U : at_end ? 2U : straight && !hazard ? 1U : 0U;
}

static inline bool TmcCore_widens(bool upper, uint64_t prior, uint64_t incoming)
{
  return upper ? prior < incoming : incoming < prior;
}

static inline bool TmcCore_stopByte(bool pair, bool nul, uint32_t x, uint32_t y)
{
  bool terminator = nul && x == 0U;
  return pair ? terminator || !(x == y) : terminator || x == y;
}

static inline uint32_t TmcCore_midpoint(uint32_t lo, uint32_t hi)
{
  return lo + (hi - lo) / 2U;
}

static inline bool
TmcCore_unordered(
  bool same,
  bool writing,
  bool other_write,
  bool atomic,
  bool other_atomic,
  uint32_t stamp,
  uint32_t observed
)
{
  return !same && (writing || other_write) && !(atomic && other_atomic) && observed < stamp;
}

static inline bool TmcCore_advances(uint32_t observed, uint32_t published)
{
  return observed < published;
}

static inline uint32_t TmcCore_deadline(uint64_t sec, uint64_t ns)
{
  return
    1000000000ULL <= ns ? 2U
                        : 9223372036854775808ULL <= sec ? 1U : sec == 0ULL && ns == 0ULL ? 1U : 0U;
}

static inline bool
TmcCore_privateUse(uint32_t kind, bool simple, bool destination, bool exports)
{
  return kind == 0U ? simple : kind == 1U && simple && destination && !exports;
}

static inline uint32_t TmcCore_palPublish(bool reused, bool verified, bool equivalent)
{
  if (equivalent)
    return TmcCore_receipt(verified, reused, true, true);
  else
    return 0U;
}

static inline bool
TmcCore_armCall(
  bool declared,
  bool bundles,
  bool assertion,
  bool assumption,
  bool overflow,
  uint64_t arity
)
{
  return
    !(!declared || bundles) &&
      (arity == 2ULL ? assertion || overflow : assumption && arity == 1ULL);
}

static inline bool
TmcCore_offsetFits(uint64_t base, uint64_t distance, uint64_t limit, bool down)
{
  return !(limit < base) && (down ? distance <= base : distance <= limit - base);
}

static inline bool TmcCore_productFits(uint64_t a, uint64_t b, uint64_t limit)
{
  return b == 0ULL || a <= limit / b;
}

static inline bool TmcCore_quotientStep(bool left, bool strict)
{
  return !(left == strict);
}

static inline uint64_t TmcCore_negMagnitude(uint64_t x, uint64_t mask)
{
  return x <= mask && mask - x < x ? mask - x + 1ULL : 0ULL;
}

static inline uint64_t TmcCore_stackDepth(uint64_t mark, uint64_t current)
{
  return 0ULL < mark && mark - 1ULL <= current ? mark - 1ULL : 18446744073709551615ULL;
}

static inline bool TmcCore_stackMatches(uint64_t depth, uint64_t stamp, uint64_t top)
{
  return depth == 0ULL ? stamp == 0ULL : 0ULL < stamp && stamp - 1ULL == top;
}

static inline bool TmcCore_fitsArray(uint64_t elements, uint32_t extent)
{
  if (extent == 0U)
    return false;
  else
  {
    uint64_t e = (uint64_t)extent;
    return elements <= 2305843009213693951ULL / e;
  }
}

static inline uint32_t
TmcCore_argLayout(
  bool byval,
  bool sret,
  bool has_call,
  bool call_byval,
  bool call_sret,
  uint64_t size,
  uint64_t call_size
)
{
  return
    byval && sret ? 3U
                  : has_call && (byval != call_byval || sret != call_sret) ? 3U
                                                                           : !byval && !sret ? 0U
                                                                                             : size
                                                                                             == 0ULL
                                                                                             ||
                                                                                               size
                                                                                               >
                                                                                                 4294967295ULL ? 3U
                                                                                                               : has_call
                                                                                                               &&
                                                                                                                 !(size
                                                                                                                 ==
                                                                                                                   call_size) ? 3U
                                                                                                                              : byval ? 1U
                                                                                                                                      : 2U;
}

static inline uint32_t TmcCore_oddInverse(uint32_t odd)
{
  uint32_t x1 = 2U - odd;
  uint32_t x2 = x1 * (2U - odd * x1);
  uint32_t x3 = x2 * (2U - odd * x2);
  uint32_t x4 = x3 * (2U - odd * x3);
  return x4 * (2U - odd * x4);
}

static inline bool TmcCore_aggregateBounds(uint32_t offset, uint32_t width, uint32_t limit)
{
  return width > 0U && (uint64_t)offset + (uint64_t)width <= (uint64_t)limit;
}

static inline uint32_t
TmcCore_rwlockAction(
  uint32_t op,
  bool has_writer,
  bool self_writer,
  uint32_t readers,
  uint32_t self_readers
)
{
  return
    op == 0U ? self_writer ? 3U : has_writer ? 1U : 0U
             : op == 1U ? has_writer ? 2U : 0U
                        : op == 2U ? self_writer || self_readers > 0U ? 3U
                                                                      : has_writer || readers > 0U ? 1U
                                                                                                   : 0U
                                   : op == 3U ? has_writer || readers > 0U ? 2U : 0U
                                              : op == 4U ? self_writer || self_readers > 0U ? 0U
                                                                                            : 3U
                                                         : op == 5U ? has_writer || readers > 0U ? 3U
                                                                                                 : 0U
                                                                    : 3U;
}


#define TmcCore_H_DEFINED
#endif /* TmcCore_H */
