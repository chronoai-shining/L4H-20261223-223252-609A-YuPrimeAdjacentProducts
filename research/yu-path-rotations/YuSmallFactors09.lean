import YuSmallProduct

namespace YuMore

theorem smallFactors1154 : ∀ i : Fin 128, 1 < Nat.gcd (1154+i.val) smallProduct := by
  decide +kernel

end YuMore
