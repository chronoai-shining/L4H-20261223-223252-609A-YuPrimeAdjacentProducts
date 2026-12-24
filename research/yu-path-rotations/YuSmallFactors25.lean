import YuSmallProduct

namespace YuMore

theorem smallFactors3202 : ∀ i : Fin 128, 1 < Nat.gcd (3202+i.val) smallProduct := by
  decide +kernel

end YuMore
