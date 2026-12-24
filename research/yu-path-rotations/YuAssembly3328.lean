import YuChunk3328
import YuChunk3360
import YuChunk3392
import YuChunk3424
import YuChunk3456
import YuChunk3488
import YuChunk3520
import YuChunk3552
import YuAssembly3072

namespace YuMore

theorem checked3328 : Good 3360 last3328 ∧
    ∀ m, 3328 ≤ m → m ≤ 3360 → 0 < yuCount m := by
  have input : Good 3328 first3328 := checked3296.1
  exact run_ok 5 3328 first3328 last3328 input leaf3328

theorem checked3360 : Good 3392 last3360 ∧
    ∀ m, 3360 ≤ m → m ≤ 3392 → 0 < yuCount m := by
  have input : Good 3360 first3360 := checked3328.1
  exact run_ok 5 3360 first3360 last3360 input leaf3360

theorem checked3392 : Good 3424 last3392 ∧
    ∀ m, 3392 ≤ m → m ≤ 3424 → 0 < yuCount m := by
  have input : Good 3392 first3392 := checked3360.1
  exact run_ok 5 3392 first3392 last3392 input leaf3392

theorem checked3424 : Good 3456 last3424 ∧
    ∀ m, 3424 ≤ m → m ≤ 3456 → 0 < yuCount m := by
  have input : Good 3424 first3424 := checked3392.1
  exact run_ok 5 3424 first3424 last3424 input leaf3424

theorem checked3456 : Good 3488 last3456 ∧
    ∀ m, 3456 ≤ m → m ≤ 3488 → 0 < yuCount m := by
  have input : Good 3456 first3456 := checked3424.1
  exact run_ok 5 3456 first3456 last3456 input leaf3456

theorem checked3488 : Good 3520 last3488 ∧
    ∀ m, 3488 ≤ m → m ≤ 3520 → 0 < yuCount m := by
  have input : Good 3488 first3488 := checked3456.1
  exact run_ok 5 3488 first3488 last3488 input leaf3488

theorem checked3520 : Good 3552 last3520 ∧
    ∀ m, 3520 ≤ m → m ≤ 3552 → 0 < yuCount m := by
  have input : Good 3520 first3520 := checked3488.1
  exact run_ok 5 3520 first3520 last3520 input leaf3520

theorem checked3552 : Good 3584 last3552 ∧
    ∀ m, 3552 ≤ m → m ≤ 3584 → 0 < yuCount m := by
  have input : Good 3552 first3552 := checked3520.1
  exact run_ok 5 3552 first3552 last3552 input leaf3552

theorem interval_upto_3584 (m : ℕ) (bound : m ≤ 3584) : 0 < yuCount m := by
  by_cases lo : m ≤ 3328
  · exact interval_upto_3328 m lo
  push Not at lo
  by_cases hi : m ≤ 3360
  · exact checked3328.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3392
  · exact checked3360.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3424
  · exact checked3392.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3456
  · exact checked3424.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3488
  · exact checked3456.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3520
  · exact checked3488.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3552
  · exact checked3520.2 m (by omega) hi
  push Not at hi
  exact checked3552.2 m (by omega) bound

end YuMore
