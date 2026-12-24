import YuSmallProduct

namespace YuMore

theorem smallFactors1794 : ∀ i : Fin 128, 1 < Nat.gcd (1794+i.val) smallProduct := by
  decide +kernel

end YuMore
