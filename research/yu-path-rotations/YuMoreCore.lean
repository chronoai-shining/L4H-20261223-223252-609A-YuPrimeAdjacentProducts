import Target
import Mathlib.Data.Nat.Prime.Basic
import YuFactorRanges
-- Prefix-rotation proof and tape-checking structure adapted from AlyciaBHZ's
-- proof in lean4human/L4H-20261223-223252-609A-YuPrimeAdjacentProducts issue #2.
-- This module uses a newly generated tape, wider fields and a larger primality bound.
namespace YuMore
def prime (p : ℕ) : Bool :=
  if p ≤ 4096 then decide p.Prime
  else decide (p ≤ 4096*4096 ∧ Nat.gcd p smallProduct = 1)

theorem prime_ok (p : ℕ) (h : prime p = true) : p.Prime := by
  unfold prime at h
  split at h
  · exact of_decide_eq_true h
  next large =>
    obtain ⟨bound, coprime⟩ := of_decide_eq_true h
    by_contra notPrime
    have factors := Nat.minFac_sq_le_self (by omega : 0 < p) notPrime
    have upper : p.minFac ≤ 4096 := by
      by_contra! gt
      have sq := Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)
      rw [pow_two] at sq
      exact (not_lt_of_ge (factors.trans bound)) sq
    have lower := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
    have gcdDvd : Nat.gcd p.minFac smallProduct ∣ Nat.gcd p smallProduct :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd _)) (Nat.gcd_dvd_right _ _)
    rw [coprime, Nat.dvd_one] at gcdDvd
    exact (Nat.ne_of_gt (smallFactors lower upper)) gcdDvd

def edge : Option ℕ → Option ℕ → Bool
  | some x, some y => prime (x*y+1)
  | _, _ => true

theorem edge_ok {a b : Option ℕ} (h : edge a b = true) :
    ∀ x ∈ a, ∀ y ∈ b, (x*y+1).Prime := by
  cases a <;> cases b <;> simp [edge] at h ⊢
  exact prime_ok _ h

def turn (i : ℕ) (l : List ℕ) := (l.take i).reverse ++ l.drop i
def allowed (i : ℕ) (l : List ℕ) := edge (l.take i).head? (l.drop i).head?
theorem turn_perm (i : ℕ) (l : List ℕ) : (turn i l).Perm l := by
  simpa [turn] using (List.reverse_perm (l.take i)).append_right (l.drop i)

theorem turn_ok (i : ℕ) (l : List ℕ) (h : yuAdjacent l) (e : allowed i l = true) :
    yuAdjacent (turn i l) := by
  unfold yuAdjacent at *
  rw [turn,List.isChain_append,List.isChain_reverse,List.getLast?_reverse]
  exact ⟨(h.take i).imp (by intro a b g; simpa [mul_comm] using g),h.drop i,edge_ok e⟩

def Good (n : ℕ) (l : List ℕ) := l.Perm (List.range' 1 n) ∧ yuAdjacent l

theorem positive (n : ℕ) (l : List ℕ) (h : Good n l) : 0 < yuCount n := by
  classical
  unfold yuCount
  rw [List.length_pos_iff_exists_mem]
  exact ⟨l,List.mem_filter.mpr ⟨List.mem_permutations'.mpr h.1,decide_eq_true h.2⟩⟩

theorem grow (n i j : ℕ) (l : List ℕ) (h : Good n l) (e : allowed i l = true)
    (f : allowed j (turn i l) = true)
    (g : edge (some (n+1)) (turn j (turn i l)).head? = true) :
    Good (n+1) ((n+1) :: turn j (turn i l)) := by
  constructor
  · rw [List.range'_concat,one_mul,add_comm 1 n]
    exact (List.Perm.cons _ ((turn_perm _ _).trans ((turn_perm _ _).trans h.1))).trans
      (List.perm_append_comm (l₁ := [n+1]))
  · have ht := turn_ok j _ (turn_ok i _ h.2 e) f
    generalize turn j (turn i l) = a at ht g ⊢
    cases a with
    | nil => simp [yuAdjacent]
    | cons x xs => exact List.IsChain.cons_cons (prime_ok _ g) ht
def step (tape offset n : ℕ) (l : List ℕ) : Option (List ℕ) :=
  let i := (tape >>> (24*(n-offset))) % 4096
  let j := (tape >>> (24*(n-offset)+12)) % 4096
  let a := turn i l
  let b := turn j a
  if allowed i l && allowed j a && edge (some (n+1)) b.head? then some ((n+1)::b) else none

def run (tape offset : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, n, l => step tape offset n l
  | k+1, n, l => (run tape offset k n l).bind (run tape offset k (n+2^k))

theorem step_ok {tape offset n : ℕ} {l r : List ℕ} (h : Good n l) (e : step tape offset n l = some r) :
    Good (n+1) r := by
  unfold step at e
  dsimp only at e
  split at e
  next ok =>
    simp only [Bool.and_eq_true] at ok
    exact (Option.some.inj e) ▸ grow _ _ _ _ h ok.1.1 ok.1.2 ok.2
  next => contradiction

theorem run_ok {tape offset : ℕ} (k n : ℕ) (l r : List ℕ) (h : Good n l) (e : run tape offset k n l = some r) :
    Good (n+2^k) r ∧ ∀ m, n ≤ m → m ≤ n+2^k → 0 < yuCount m := by
  induction k generalizing n l r with
  | zero =>
    rw [pow_zero]
    have g := step_ok h e
    refine ⟨g, fun m a b => ?_⟩
    rcases (show m = n ∨ m = n+1 by omega) with rfl|rfl
    · exact positive _ _ h
    · exact positive _ _ g
  | succ k ih =>
    rw [run,Option.bind_eq_some_iff] at e
    obtain ⟨b,f,g⟩ := e
    obtain ⟨hb,left⟩ := ih _ _ _ h f
    obtain ⟨hr,right⟩ := ih _ _ _ hb g
    rw [pow_succ, mul_two, ← add_assoc]
    refine ⟨hr, fun m a c => ?_⟩
    rcases le_total m (n+2^k) with u|u
    · exact left m a u
    · exact right m u c

end YuMore
