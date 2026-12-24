import YuSmallProduct

namespace YuMore

theorem smallFactors1538 : ∀ i : Fin 128, 1 < Nat.gcd (1538+i.val) smallProduct := by
  decide +kernel

end YuMore
