import YuChunk3584
import YuChunk3616
import YuChunk3648
import YuChunk3680
import YuChunk3712
import YuChunk3744
import YuChunk3776
import YuChunk3808
import YuAssembly3328

namespace YuMore

theorem checked3584 : Good 3616 last3584 ∧
    ∀ m, 3584 ≤ m → m ≤ 3616 → 0 < yuCount m := by
  have input : Good 3584 first3584 := checked3552.1
  exact run_ok 5 3584 first3584 last3584 input leaf3584

theorem checked3616 : Good 3648 last3616 ∧
    ∀ m, 3616 ≤ m → m ≤ 3648 → 0 < yuCount m := by
  have input : Good 3616 first3616 := checked3584.1
  exact run_ok 5 3616 first3616 last3616 input leaf3616

theorem checked3648 : Good 3680 last3648 ∧
    ∀ m, 3648 ≤ m → m ≤ 3680 → 0 < yuCount m := by
  have input : Good 3648 first3648 := checked3616.1
  exact run_ok 5 3648 first3648 last3648 input leaf3648

theorem checked3680 : Good 3712 last3680 ∧
    ∀ m, 3680 ≤ m → m ≤ 3712 → 0 < yuCount m := by
  have input : Good 3680 first3680 := checked3648.1
  exact run_ok 5 3680 first3680 last3680 input leaf3680

theorem checked3712 : Good 3744 last3712 ∧
    ∀ m, 3712 ≤ m → m ≤ 3744 → 0 < yuCount m := by
  have input : Good 3712 first3712 := checked3680.1
  exact run_ok 5 3712 first3712 last3712 input leaf3712

theorem checked3744 : Good 3776 last3744 ∧
    ∀ m, 3744 ≤ m → m ≤ 3776 → 0 < yuCount m := by
  have input : Good 3744 first3744 := checked3712.1
  exact run_ok 5 3744 first3744 last3744 input leaf3744

theorem checked3776 : Good 3808 last3776 ∧
    ∀ m, 3776 ≤ m → m ≤ 3808 → 0 < yuCount m := by
  have input : Good 3776 first3776 := checked3744.1
  exact run_ok 5 3776 first3776 last3776 input leaf3776

theorem checked3808 : Good 3840 last3808 ∧
    ∀ m, 3808 ≤ m → m ≤ 3840 → 0 < yuCount m := by
  have input : Good 3808 first3808 := checked3776.1
  exact run_ok 5 3808 first3808 last3808 input leaf3808

theorem interval_upto_3840 (m : ℕ) (bound : m ≤ 3840) : 0 < yuCount m := by
  by_cases lo : m ≤ 3584
  · exact interval_upto_3584 m lo
  push Not at lo
  by_cases hi : m ≤ 3616
  · exact checked3584.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3648
  · exact checked3616.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3680
  · exact checked3648.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3712
  · exact checked3680.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3744
  · exact checked3712.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3776
  · exact checked3744.2 m (by omega) hi
  push Not at hi
  by_cases hi : m ≤ 3808
  · exact checked3776.2 m (by omega) hi
  push Not at hi
  exact checked3808.2 m (by omega) bound

end YuMore
