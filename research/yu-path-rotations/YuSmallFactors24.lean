import YuSmallProduct

namespace YuMore

theorem smallFactors3074 : ∀ i : Fin 128, 1 < Nat.gcd (3074+i.val) smallProduct := by
  decide +kernel

end YuMore
