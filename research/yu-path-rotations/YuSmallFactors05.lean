import YuSmallProduct

namespace YuMore

theorem smallFactors642 : ∀ i : Fin 128, 1 < Nat.gcd (642+i.val) smallProduct := by
  decide +kernel

end YuMore
