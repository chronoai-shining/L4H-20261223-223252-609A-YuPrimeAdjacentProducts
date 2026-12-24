import YuSmallProduct

namespace YuMore

theorem smallFactors2690 : ∀ i : Fin 128, 1 < Nat.gcd (2690+i.val) smallProduct := by
  decide +kernel

end YuMore
