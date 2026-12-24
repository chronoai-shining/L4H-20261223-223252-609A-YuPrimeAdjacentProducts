import YuSmallProduct

namespace YuMore

theorem smallFactors3970 : ∀ i : Fin 127, 1 < Nat.gcd (3970+i.val) smallProduct := by
  decide +kernel

end YuMore
