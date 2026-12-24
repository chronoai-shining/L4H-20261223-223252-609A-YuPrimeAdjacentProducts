import YuSmallProduct

namespace YuMore

theorem smallFactors514 : ∀ i : Fin 128, 1 < Nat.gcd (514+i.val) smallProduct := by
  decide +kernel

end YuMore
