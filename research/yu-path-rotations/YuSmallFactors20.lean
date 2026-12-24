import YuSmallProduct

namespace YuMore

theorem smallFactors2562 : ∀ i : Fin 128, 1 < Nat.gcd (2562+i.val) smallProduct := by
  decide +kernel

end YuMore
