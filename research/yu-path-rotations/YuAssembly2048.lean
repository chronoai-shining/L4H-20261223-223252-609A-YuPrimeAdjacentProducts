import YuChunk2048
import YuChunk2080
import YuChunk2112
import YuChunk2144
import YuChunk2176
import YuChunk2208
import YuChunk2240
import YuChunk2272
import YuInitial

namespace YuMore

theorem checked2048 : Good 2080 last2048 ∧
    ∀ m, 2048 ≤ m → m ≤ 2080 → 0 < yuCount m := by
  have input : Good 2048 first2048 := initial
  exact run_ok 5 2048 first2048 last2048 input leaf2048

theorem checked2080 : Good 2112 last2080 ∧
    ∀ m, 2080 ≤ m → m ≤ 2112 → 0 < yuCount m := by
  have input : Good 2080 first2080 := checked2048.1
  exact run_ok 5 2080 first2080 last2080 input leaf2080

theorem checked2112 : Good 2144 last2112 ∧
    ∀ m, 2112 ≤ m → m ≤ 2144 → 0 < yuCount m := by
  have input : Good 2112 first2112 := checked2080.1
  exact run_ok 5 2112 first2112 last2112 input leaf2112

theorem checked2144 : Good 2176 last2144 ∧
    ∀ m, 2144 ≤ m → m ≤ 2176 → 0 < yuCount m := by
  have input : Good 2144 first2144 := checked2112.1
  exact run_ok 5 2144 first2144 last2144 input leaf2144

theorem checked2176 : Good 2208 last2176 ∧
    ∀ m, 2176 ≤ m → m ≤ 2208 → 0 < yuCount m := by
  have input : Good 2176 first2176 := checked2144.1
  exact run_ok 5 2176 first2176 last2176 input leaf2176

theorem checked2208 : Good 2240 last2208 ∧
    ∀ m, 2208 ≤ m → m ≤ 2240 → 0 < yuCount m := by
  have input : Good 2208 first2208 := checked2176.1
  exact run_ok 5 2208 first2208 last2208 input leaf2208

theorem checked2240 : Good 2272 last2240 ∧
    ∀ m, 2240 ≤ m → m ≤ 2272 → 0 < yuCount m := by
  have input : Good 2240 first2240 := checked2208.1
  exact run_ok 5 2240 first2240 last2240 input leaf2240

theorem checked2272 : Good 2304 last2272 ∧
    ∀ m, 2272 ≤ m → m ≤ 2304 → 0 < yuCount m := by
  have input : Good 2272 first2272 := checked2240.1
  exact run_ok 5 2272 first2272 last2272 input leaf2272

theorem interval_upto_2304 (m : ℕ) (bound : m ≤ 2304) : 0 < yuCount m := by
  by_cases lo : m ≤ 2048
  · exact YuExtended.interval m lo
  push Not at lo
  by_cases hi : m ≤ 2080
  · exact checked2048.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2112
  · exact checked2080.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2144
  · exact checked2112.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2176
  · exact checked2144.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2208
  · exact checked2176.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2240
  · exact checked2208.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2272
  · exact checked2240.2 m (by omega) hi
  push Not at hi
  exact checked2272.2 m (by omega) bound

end YuMore
