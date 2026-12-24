import YuSmallProduct

namespace YuMore

theorem smallFactors2434 : ∀ i : Fin 128, 1 < Nat.gcd (2434+i.val) smallProduct := by
  decide +kernel

end YuMore
