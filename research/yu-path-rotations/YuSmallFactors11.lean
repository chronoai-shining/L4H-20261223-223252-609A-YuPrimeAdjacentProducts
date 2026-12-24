import YuSmallProduct

namespace YuMore

theorem smallFactors1410 : ∀ i : Fin 128, 1 < Nat.gcd (1410+i.val) smallProduct := by
  decide +kernel

end YuMore
