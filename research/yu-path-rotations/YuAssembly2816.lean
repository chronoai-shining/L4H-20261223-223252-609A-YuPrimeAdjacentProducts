import YuChunk2816
import YuChunk2848
import YuChunk2880
import YuChunk2912
import YuChunk2944
import YuChunk2976
import YuChunk3008
import YuChunk3040
import YuAssembly2560

namespace YuMore

theorem checked2816 : Good 2848 last2816 ∧
    ∀ m, 2816 ≤ m → m ≤ 2848 → 0 < yuCount m := by
  have input : Good 2816 first2816 := checked2784.1
  exact run_ok 5 2816 first2816 last2816 input leaf2816

theorem checked2848 : Good 2880 last2848 ∧
    ∀ m, 2848 ≤ m → m ≤ 2880 → 0 < yuCount m := by
  have input : Good 2848 first2848 := checked2816.1
  exact run_ok 5 2848 first2848 last2848 input leaf2848

theorem checked2880 : Good 2912 last2880 ∧
    ∀ m, 2880 ≤ m → m ≤ 2912 → 0 < yuCount m := by
  have input : Good 2880 first2880 := checked2848.1
  exact run_ok 5 2880 first2880 last2880 input leaf2880

theorem checked2912 : Good 2944 last2912 ∧
    ∀ m, 2912 ≤ m → m ≤ 2944 → 0 < yuCount m := by
  have input : Good 2912 first2912 := checked2880.1
  exact run_ok 5 2912 first2912 last2912 input leaf2912

theorem checked2944 : Good 2976 last2944 ∧
    ∀ m, 2944 ≤ m → m ≤ 2976 → 0 < yuCount m := by
  have input : Good 2944 first2944 := checked2912.1
  exact run_ok 5 2944 first2944 last2944 input leaf2944

theorem checked2976 : Good 3008 last2976 ∧
    ∀ m, 2976 ≤ m → m ≤ 3008 → 0 < yuCount m := by
  have input : Good 2976 first2976 := checked2944.1
  exact run_ok 5 2976 first2976 last2976 input leaf2976

theorem checked3008 : Good 3040 last3008 ∧
    ∀ m, 3008 ≤ m → m ≤ 3040 → 0 < yuCount m := by
  have input : Good 3008 first3008 := checked2976.1
  exact run_ok 5 3008 first3008 last3008 input leaf3008

theorem checked3040 : Good 3072 last3040 ∧
    ∀ m, 3040 ≤ m → m ≤ 3072 → 0 < yuCount m := by
  have input : Good 3040 first3040 := checked3008.1
  exact run_ok 5 3040 first3040 last3040 input leaf3040

theorem interval_upto_3072 (m : ℕ) (bound : m ≤ 3072) : 0 < yuCount m := by
  by_cases lo : m ≤ 2816
  · exact interval_upto_2816 m lo
  push Not at lo
  by_cases hi : m ≤ 2848
  · exact checked2816.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2880
  · exact checked2848.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2912
  · exact checked2880.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2944
  · exact checked2912.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 2976
  · exact checked2944.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3008
  · exact checked2976.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3040
  · exact checked3008.2 m (by omega) hi
  push Not at hi
  exact checked3040.2 m (by omega) bound

end YuMore
