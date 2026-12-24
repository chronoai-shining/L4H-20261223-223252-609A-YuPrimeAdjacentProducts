import YuChunk2304
import YuChunk2336
import YuChunk2368
import YuChunk2400
import YuChunk2432
import YuChunk2464
import YuChunk2496
import YuChunk2528
import YuAssembly2048

namespace YuMore

theorem checked2304 : Good 2336 last2304 ∧
    ∀ m, 2304 ≤ m → m ≤ 2336 → 0 < yuCount m := by
  have input : Good 2304 first2304 := checked2272.1
  exact run_ok 5 2304 first2304 last2304 input leaf2304

theorem checked2336 : Good 2368 last2336 ∧
    ∀ m, 2336 ≤ m → m ≤ 2368 → 0 < yuCount m := by
  have input : Good 2336 first2336 := checked2304.1
  exact run_ok 5 2336 first2336 last2336 input leaf2336

theorem checked2368 : Good 2400 last2368 ∧
    ∀ m, 2368 ≤ m → m ≤ 2400 → 0 < yuCount m := by
  have input : Good 2368 first2368 := checked2336.1
  exact run_ok 5 2368 first2368 last2368 input leaf2368

theorem checked2400 : Good 2432 last2400 ∧
    ∀ m, 2400 ≤ m → m ≤ 2432 → 0 < yuCount m := by
  have input : Good 2400 first2400 := checked2368.1
  exact run_ok 5 2400 first2400 last2400 input leaf2400

theorem checked2432 : Good 2464 last2432 ∧
    ∀ m, 2432 ≤ m → m ≤ 2464 → 0 < yuCount m := by
  have input : Good 2432 first2432 := checked2400.1
  exact run_ok 5 2432 first2432 last2432 input leaf2432

theorem checked2464 : Good 2496 last2464 ∧
    ∀ m, 2464 ≤ m → m ≤ 2496 → 0 < yuCount m := by
  have input : Good 2464 first2464 := checked2432.1
  exact run_ok 5 2464 first2464 last2464 input leaf2464

theorem checked2496 : Good 2528 last2496 ∧
    ∀ m, 2496 ≤ m → m ≤ 2528 → 0 < yuCount m := by
  have input : Good 2496 first2496 := checked2464.1
  exact run_ok 5 2496 first2496 last2496 input leaf2496

theorem checked2528 : Good 2560 last2528 ∧
    ∀ m, 2528 ≤ m → m ≤ 2560 → 0 < yuCount m := by
  have input : Good 2528 first2528 := checked2496.1
  exact run_ok 5 2528 first2528 last2528 input leaf2528

theorem interval_upto_2560 (m : ℕ) (bound : m ≤ 2560) : 0 < yuCount m := by
  by_cases lo : m ≤ 2304
  · exact interval_upto_2304 m lo
  push Not at lo
  by_cases hi : m ≤ 2336
  · exact checked2304.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2368
  · exact checked2336.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2400
  · exact checked2368.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2432
  · exact checked2400.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2464
  · exact checked2432.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2496
  · exact checked2464.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2528
  · exact checked2496.2 m (by omega) hi
  push Not at hi
  exact checked2528.2 m (by omega) bound

end YuMore
