import YuSmallProduct

namespace YuMore

theorem smallFactors1922 : ∀ i : Fin 128, 1 < Nat.gcd (1922+i.val) smallProduct := by
  decide +kernel

end YuMore
