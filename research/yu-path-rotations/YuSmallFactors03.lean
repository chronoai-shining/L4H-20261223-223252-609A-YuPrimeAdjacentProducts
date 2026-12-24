import YuSmallProduct

namespace YuMore

theorem smallFactors386 : ∀ i : Fin 128, 1 < Nat.gcd (386+i.val) smallProduct := by
  decide +kernel

end YuMore
