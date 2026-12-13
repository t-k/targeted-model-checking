#pragma once
#include <cstddef>
#include <cstdint>

namespace ir {
// 同じ呼出しから分かれ、同期操作を経ずに戻ってきた単一スレッドの経路だけを対象にする。
inline bool canCombine(uint64_t call, uint64_t other, size_t workers, uint64_t before, uint64_t after) {
    return call != 0 && call == other && workers == 1 && before == after;
}

// 復帰を待つ状態を取り出さず、先の反復で保留した出口だけをまとめる。
inline bool laterExit(unsigned previous, unsigned current, uint64_t parked) {
    return !parked && previous < current;
}
} // namespace ir
