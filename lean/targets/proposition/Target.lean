import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Prime.Defs

def yuAdjacent (l : List ℕ) : Prop :=
  l.IsChain (fun x y => (x * y + 1).Prime)

open scoped Classical

noncomputable def yuCount (n : ℕ) : ℕ :=
  (((List.range' 1 n).permutations').filter (fun l => decide (yuAdjacent l))).length

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < yuCount n
