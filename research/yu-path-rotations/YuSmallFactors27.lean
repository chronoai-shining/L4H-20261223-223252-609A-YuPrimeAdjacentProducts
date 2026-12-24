import YuSmallProduct

namespace YuMore

theorem smallFactors3458 : ∀ i : Fin 128, 1 < Nat.gcd (3458+i.val) smallProduct := by
  decide +kernel

end YuMore
