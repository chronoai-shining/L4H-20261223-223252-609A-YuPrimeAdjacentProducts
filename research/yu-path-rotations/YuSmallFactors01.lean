import YuSmallProduct

namespace YuMore

theorem smallFactors130 : ∀ i : Fin 128, 1 < Nat.gcd (130+i.val) smallProduct := by
  decide +kernel

end YuMore
