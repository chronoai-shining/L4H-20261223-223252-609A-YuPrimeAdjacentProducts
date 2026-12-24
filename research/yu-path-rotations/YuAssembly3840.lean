import YuChunk3840
import YuChunk3872
import YuChunk3904
import YuChunk3936
import YuChunk3968
import YuChunk4000
import YuChunk4032
import YuChunk4064
import YuAssembly3584

namespace YuMore

theorem checked3840 : Good 3872 last3840 ∧
    ∀ m, 3840 ≤ m → m ≤ 3872 → 0 < yuCount m := by
  have input : Good 3840 first3840 := checked3808.1
  exact run_ok 5 3840 first3840 last3840 input leaf3840

theorem checked3872 : Good 3904 last3872 ∧
    ∀ m, 3872 ≤ m → m ≤ 3904 → 0 < yuCount m := by
  have input : Good 3872 first3872 := checked3840.1
  exact run_ok 5 3872 first3872 last3872 input leaf3872

theorem checked3904 : Good 3936 last3904 ∧
    ∀ m, 3904 ≤ m → m ≤ 3936 → 0 < yuCount m := by
  have input : Good 3904 first3904 := checked3872.1
  exact run_ok 5 3904 first3904 last3904 input leaf3904

theorem checked3936 : Good 3968 last3936 ∧
    ∀ m, 3936 ≤ m → m ≤ 3968 → 0 < yuCount m := by
  have input : Good 3936 first3936 := checked3904.1
  exact run_ok 5 3936 first3936 last3936 input leaf3936

theorem checked3968 : Good 4000 last3968 ∧
    ∀ m, 3968 ≤ m → m ≤ 4000 → 0 < yuCount m := by
  have input : Good 3968 first3968 := checked3936.1
  exact run_ok 5 3968 first3968 last3968 input leaf3968

theorem checked4000 : Good 4032 last4000 ∧
    ∀ m, 4000 ≤ m → m ≤ 4032 → 0 < yuCount m := by
  have input : Good 4000 first4000 := checked3968.1
  exact run_ok 5 4000 first4000 last4000 input leaf4000

theorem checked4032 : Good 4064 last4032 ∧
    ∀ m, 4032 ≤ m → m ≤ 4064 → 0 < yuCount m := by
  have input : Good 4032 first4032 := checked4000.1
  exact run_ok 5 4032 first4032 last4032 input leaf4032

theorem checked4064 : Good 4096 last4064 ∧
    ∀ m, 4064 ≤ m → m ≤ 4096 → 0 < yuCount m := by
  have input : Good 4064 first4064 := checked4032.1
  exact run_ok 5 4064 first4064 last4064 input leaf4064

theorem interval_upto_4096 (m : ℕ) (bound : m ≤ 4096) : 0 < yuCount m := by
  by_cases lo : m ≤ 3840
  · exact interval_upto_3840 m lo
  push Not at lo
  by_cases hi : m ≤ 3872
  · exact checked3840.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3904
  · exact checked3872.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3936
  · exact checked3904.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3968
  · exact checked3936.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 4000
  · exact checked3968.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 4032
  · exact checked4000.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 4064
  · exact checked4032.2 m (by omega) hi
  push Not at hi
  exact checked4064.2 m (by omega) bound

theorem reduction : wishpool_target_prop ↔ ∀ m : ℕ, 4097 ≤ m → 0 < yuCount m := by
  constructor
  · exact fun H m _ => H m
  · intro H m
    by_cases bound : m ≤ 4096
    · exact interval_upto_4096 m bound
    · exact H m (by omega)

#print axioms interval_upto_4096
#print axioms reduction

end YuMore
