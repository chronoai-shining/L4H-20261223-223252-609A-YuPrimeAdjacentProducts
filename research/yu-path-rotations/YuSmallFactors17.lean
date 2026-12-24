import YuSmallProduct

namespace YuMore

theorem smallFactors2178 : ∀ i : Fin 128, 1 < Nat.gcd (2178+i.val) smallProduct := by
  decide +kernel

end YuMore
