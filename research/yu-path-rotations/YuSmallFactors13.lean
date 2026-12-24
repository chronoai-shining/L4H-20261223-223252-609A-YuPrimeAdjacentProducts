import YuSmallProduct

namespace YuMore

theorem smallFactors1666 : ∀ i : Fin 128, 1 < Nat.gcd (1666+i.val) smallProduct := by
  decide +kernel

end YuMore
