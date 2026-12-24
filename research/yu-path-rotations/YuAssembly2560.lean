import YuChunk2560
import YuChunk2592
import YuChunk2624
import YuChunk2656
import YuChunk2688
import YuChunk2720
import YuChunk2752
import YuChunk2784
import YuAssembly2304

namespace YuMore

theorem checked2560 : Good 2592 last2560 ∧
    ∀ m, 2560 ≤ m → m ≤ 2592 → 0 < yuCount m := by
  have input : Good 2560 first2560 := checked2528.1
  exact run_ok 5 2560 first2560 last2560 input leaf2560

theorem checked2592 : Good 2624 last2592 ∧
    ∀ m, 2592 ≤ m → m ≤ 2624 → 0 < yuCount m := by
  have input : Good 2592 first2592 := checked2560.1
  exact run_ok 5 2592 first2592 last2592 input leaf2592

theorem checked2624 : Good 2656 last2624 ∧
    ∀ m, 2624 ≤ m → m ≤ 2656 → 0 < yuCount m := by
  have input : Good 2624 first2624 := checked2592.1
  exact run_ok 5 2624 first2624 last2624 input leaf2624

theorem checked2656 : Good 2688 last2656 ∧
    ∀ m, 2656 ≤ m → m ≤ 2688 → 0 < yuCount m := by
  have input : Good 2656 first2656 := checked2624.1
  exact run_ok 5 2656 first2656 last2656 input leaf2656

theorem checked2688 : Good 2720 last2688 ∧
    ∀ m, 2688 ≤ m → m ≤ 2720 → 0 < yuCount m := by
  have input : Good 2688 first2688 := checked2656.1
  exact run_ok 5 2688 first2688 last2688 input leaf2688

theorem checked2720 : Good 2752 last2720 ∧
    ∀ m, 2720 ≤ m → m ≤ 2752 → 0 < yuCount m := by
  have input : Good 2720 first2720 := checked2688.1
  exact run_ok 5 2720 first2720 last2720 input leaf2720

theorem checked2752 : Good 2784 last2752 ∧
    ∀ m, 2752 ≤ m → m ≤ 2784 → 0 < yuCount m := by
  have input : Good 2752 first2752 := checked2720.1
  exact run_ok 5 2752 first2752 last2752 input leaf2752

theorem checked2784 : Good 2816 last2784 ∧
    ∀ m, 2784 ≤ m → m ≤ 2816 → 0 < yuCount m := by
  have input : Good 2784 first2784 := checked2752.1
  exact run_ok 5 2784 first2784 last2784 input leaf2784

theorem interval_upto_2816 (m : ℕ) (bound : m ≤ 2816) : 0 < yuCount m := by
  by_cases lo : m ≤ 2560
  · exact interval_upto_2560 m lo
  push Not at lo
  by_cases hi : m ≤ 2592
  · exact checked2560.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2624
  · exact checked2592.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2656
  · exact checked2624.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2688
  · exact checked2656.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2720
  · exact checked2688.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2752
  · exact checked2720.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2784
  · exact checked2752.2 m (by omega) hi
  push Not at hi
  exact checked2784.2 m (by omega) bound

end YuMore
