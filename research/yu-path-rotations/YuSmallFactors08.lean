import YuSmallProduct

namespace YuMore

theorem smallFactors1026 : ∀ i : Fin 128, 1 < Nat.gcd (1026+i.val) smallProduct := by
  decide +kernel

end YuMore
