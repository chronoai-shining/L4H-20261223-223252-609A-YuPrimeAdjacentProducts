import YuSmallProduct

namespace YuMore

theorem smallFactors898 : ∀ i : Fin 128, 1 < Nat.gcd (898+i.val) smallProduct := by
  decide +kernel

end YuMore
