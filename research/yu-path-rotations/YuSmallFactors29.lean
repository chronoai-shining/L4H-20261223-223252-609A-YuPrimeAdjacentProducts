import YuSmallProduct

namespace YuMore

theorem smallFactors3714 : ∀ i : Fin 128, 1 < Nat.gcd (3714+i.val) smallProduct := by
  decide +kernel

end YuMore
