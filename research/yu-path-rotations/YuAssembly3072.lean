import YuChunk3072
import YuChunk3104
import YuChunk3136
import YuChunk3168
import YuChunk3200
import YuChunk3232
import YuChunk3264
import YuChunk3296
import YuAssembly2816

namespace YuMore

theorem checked3072 : Good 3104 last3072 ∧
    ∀ m, 3072 ≤ m → m ≤ 3104 → 0 < yuCount m := by
  have input : Good 3072 first3072 := checked3040.1
  exact run_ok 5 3072 first3072 last3072 input leaf3072

theorem checked3104 : Good 3136 last3104 ∧
    ∀ m, 3104 ≤ m → m ≤ 3136 → 0 < yuCount m := by
  have input : Good 3104 first3104 := checked3072.1
  exact run_ok 5 3104 first3104 last3104 input leaf3104

theorem checked3136 : Good 3168 last3136 ∧
    ∀ m, 3136 ≤ m → m ≤ 3168 → 0 < yuCount m := by
  have input : Good 3136 first3136 := checked3104.1
  exact run_ok 5 3136 first3136 last3136 input leaf3136

theorem checked3168 : Good 3200 last3168 ∧
    ∀ m, 3168 ≤ m → m ≤ 3200 → 0 < yuCount m := by
  have input : Good 3168 first3168 := checked3136.1
  exact run_ok 5 3168 first3168 last3168 input leaf3168

theorem checked3200 : Good 3232 last3200 ∧
    ∀ m, 3200 ≤ m → m ≤ 3232 → 0 < yuCount m := by
  have input : Good 3200 first3200 := checked3168.1
  exact run_ok 5 3200 first3200 last3200 input leaf3200

theorem checked3232 : Good 3264 last3232 ∧
    ∀ m, 3232 ≤ m → m ≤ 3264 → 0 < yuCount m := by
  have input : Good 3232 first3232 := checked3200.1
  exact run_ok 5 3232 first3232 last3232 input leaf3232

theorem checked3264 : Good 3296 last3264 ∧
    ∀ m, 3264 ≤ m → m ≤ 3296 → 0 < yuCount m := by
  have input : Good 3264 first3264 := checked3232.1
  exact run_ok 5 3264 first3264 last3264 input leaf3264

theorem checked3296 : Good 3328 last3296 ∧
    ∀ m, 3296 ≤ m → m ≤ 3328 → 0 < yuCount m := by
  have input : Good 3296 first3296 := checked3264.1
  exact run_ok 5 3296 first3296 last3296 input leaf3296

theorem interval_upto_3328 (m : ℕ) (bound : m ≤ 3328) : 0 < yuCount m := by
  by_cases lo : m ≤ 3072
  · exact interval_upto_3072 m lo
  push Not at lo
  by_cases hi : m ≤ 3104
  · exact checked3072.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3136
  · exact checked3104.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3168
  · exact checked3136.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3200
  · exact checked3168.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3232
  · exact checked3200.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3264
  · exact checked3232.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3296
  · exact checked3264.2 m (by omega) hi
  push Not at hi
  exact checked3296.2 m (by omega) bound

end YuMore
