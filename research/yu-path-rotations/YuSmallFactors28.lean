import YuSmallProduct

namespace YuMore

theorem smallFactors3586 : ∀ i : Fin 128, 1 < Nat.gcd (3586+i.val) smallProduct := by
  decide +kernel

end YuMore
