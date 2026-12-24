import YuSmallProduct

namespace YuMore

theorem smallFactors1282 : ∀ i : Fin 128, 1 < Nat.gcd (1282+i.val) smallProduct := by
  decide +kernel

end YuMore
