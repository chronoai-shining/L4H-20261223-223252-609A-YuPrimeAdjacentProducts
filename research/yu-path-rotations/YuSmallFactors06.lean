import YuSmallProduct

namespace YuMore

theorem smallFactors770 : ∀ i : Fin 128, 1 < Nat.gcd (770+i.val) smallProduct := by
  decide +kernel

end YuMore
