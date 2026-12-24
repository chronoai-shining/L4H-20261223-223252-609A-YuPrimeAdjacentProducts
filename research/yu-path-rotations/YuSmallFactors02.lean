import YuSmallProduct

namespace YuMore

theorem smallFactors258 : ∀ i : Fin 128, 1 < Nat.gcd (258+i.val) smallProduct := by
  decide +kernel

end YuMore
