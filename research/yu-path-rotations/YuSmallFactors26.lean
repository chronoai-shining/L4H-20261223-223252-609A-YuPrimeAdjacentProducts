import YuSmallProduct

namespace YuMore

theorem smallFactors3330 : ∀ i : Fin 128, 1 < Nat.gcd (3330+i.val) smallProduct := by
  decide +kernel

end YuMore
