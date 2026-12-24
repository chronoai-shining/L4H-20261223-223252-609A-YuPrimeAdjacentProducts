import YuSmallProduct

namespace YuMore

theorem smallFactors2050 : ∀ i : Fin 128, 1 < Nat.gcd (2050+i.val) smallProduct := by
  decide +kernel

end YuMore
