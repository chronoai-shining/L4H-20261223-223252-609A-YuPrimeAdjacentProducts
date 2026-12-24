import YuSmallProduct

namespace YuMore

theorem smallFactors2306 : ∀ i : Fin 128, 1 < Nat.gcd (2306+i.val) smallProduct := by
  decide +kernel

end YuMore
