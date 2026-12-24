import YuSmallProduct

namespace YuMore

theorem smallFactors2818 : ∀ i : Fin 128, 1 < Nat.gcd (2818+i.val) smallProduct := by
  decide +kernel

end YuMore
