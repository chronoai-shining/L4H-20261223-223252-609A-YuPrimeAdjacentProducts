import YuSmallProduct

namespace YuMore

theorem smallFactors2 : ∀ i : Fin 128, 1 < Nat.gcd (2+i.val) smallProduct := by
  decide +kernel

end YuMore
