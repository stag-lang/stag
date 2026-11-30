// Pure C compilation unit for official AFL++ `afl-mutations.h`
#include "afl-fuzz.h"
#include "afl-mutations.h"

u32 stag_afl_mutate(afl_state_t *afl, u8 *buf, u32 len, u32 steps, bool is_text,
                   bool is_exploration, u8 *splice_buf, u32 splice_len, u32 max_len) {
    return afl_mutate(afl, buf, len, steps, is_text, is_exploration, splice_buf, splice_len,
                      max_len);
}
