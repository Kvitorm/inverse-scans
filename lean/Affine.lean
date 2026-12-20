import Histogram
import Mathlib.Dynamics.PeriodicPts.Defs
namespace PAP01
open Matrix Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def aff (d a b : Bool) : Mask := (d,d^^b,d^^a,d^^a^^b)
def dimH (a b : Bool) (n : ℕ) : ℕ :=
  if a then (if b then (if 3 ∣ n then 2 else 0) else 1)
  else (if b then (if 2 ∣ n then 2 else 1) else 0)

theorem affineLaw : ∀ d a b l c r : Bool,
    law (aff d a b) l c r = (l ^^ d ^^ (a && c) ^^ (b && r)) := by decide +kernel

theorem affineCodes : ∀ d : Bool,
    (code (law (aff d false false)),code (law (aff d true false)),
     code (law (aff d false true)),code (law (aff d true true))) =
    if d then (15,195,165,105) else (240,60,90,150) := by decide +kernel

def linStep (a b : Bool) := step (aff false a b) false
def fc (f : Pair → Pair) := (Finset.univ.filter (fun p => f p = p)).card

theorem zerosFollow (a b : Bool) (n : ℕ) (p : Pair) :
    follow (aff false a b) n p (fun _ => false) = (linStep a b)^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [follow, Function.iterate_succ_apply]
    exact ih _

theorem fixedTable (a b : Bool) (n : ℕ) [NeZero n] :
    fc ((linStep a b)^[n]) = 2^dimH a b n := by
  have pos := NeZero.pos n
  cases a <;> cases b
  · match n with
    | 0 => omega
    | 1 => decide +kernel
    | k+2 =>
      have e : (linStep false false)^[k+2] = (linStep false false)^[2] := by
        funext p
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed ((by decide +kernel :
          ∀ q, linStep false false ((linStep false false)^[2] q) =
          (linStep false false)^[2] q) p) k
      rw [e]
      change fc _ = 2^(0:ℕ)
      decide +kernel
  · have e : (linStep false true)^[n] = (linStep false true)^[n%2] := by
      funext p
      exact (Function.IsPeriodicPt.iterate_mod_apply
        ((by decide +kernel : ∀ q, (linStep false true)^[2] q = q) p) n).symm
    simp only [e, dimH, Nat.dvd_iff_mod_eq_zero, Bool.false_eq_true, ↓reduceIte]
    rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp only [h] <;> decide +kernel
  · match n with
    | 0 => omega
    | k+1 =>
      have e : (linStep true false)^[k+1] = linStep true false := by
        funext p
        rw [Function.iterate_succ_apply]
        exact Function.iterate_fixed ((by decide +kernel :
          ∀ q, linStep true false (linStep true false q) = linStep true false q) p) k
      rw [e]
      change fc _ = 2^(1:ℕ)
      decide +kernel
  · have e : (linStep true true)^[n] = (linStep true true)^[n%3] := by
      funext p
      exact (Function.IsPeriodicPt.iterate_mod_apply
        ((by decide +kernel : ∀ q, (linStep true true)^[3] q = q) p) n).symm
    simp only [e, dimH, Nat.dvd_iff_mod_eq_zero, ↓reduceIte]
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h <;> simp only [h] <;> decide +kernel

variable {n : ℕ} [NeZero n]
theorem zeroCard (a b : Bool) (n : ℕ) [NeZero n] :
    degreeAt (aff false a b) (fun _ : ZMod n => false) = 2^dimH a b n := by
  rw [degreeAt, Fintype.card_congr (fiberEquiv _ _), ← fixedTable]
  change Fintype.card {p : Pair // follow (aff false a b) n p (fun _ => false) = p} = _
  simp only [zerosFollow, fc, Fintype.card_subtype]

def shiftWord (x : RingWord n) : RingWord n ≃ RingWord n where
  toFun t i := t i ^^ x i
  invFun t i := t i ^^ x i
  left_inv t := by funext i; simp
  right_inv t := by funext i; simp

def translateEquiv (d a b : Bool) (x : RingWord n) :
    Fiber (aff false a b) (fun _ : ZMod n => false) ≃
    Fiber (aff d a b) (globalMap (aff d a b) x) := by
  apply Equiv.subtypeEquiv (shiftWord x)
  intro t
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  exact (by decide +kernel : ∀ d a b l c r u v w : Bool,
    law (aff false a b) l c r = false ↔
      law (aff d a b) (l ^^ u) (c ^^ v) (r ^^ w) = law (aff d a b) u v w)
    d a b (t (i-1)) (t i) (t (i+1)) (x (i-1)) (x i) (x (i+1))

theorem affImage (d a b : Bool) (x : RingWord n) :
    degreeAt (aff d a b) (globalMap (aff d a b) x) = 2^dimH a b n :=
  (Fintype.card_congr (translateEquiv d a b x).symm).trans (zeroCard a b n)

theorem affineHist (d a b : Bool) (n : ℕ) [NeZero n] :
    dimH a b n ≤ n ∧ hist (aff d a b) n (2^dimH a b n) = 2^(n-dimH a b n) ∧
    hist (aff d a b) n 0 = 2^n - 2^(n-dimH a b n) ∧
    ∀ j, j ≠ 0 → j ≠ 2^dimH a b n → hist (aff d a b) n j = 0 := by
  let g := aff d a b
  let k := 2^dimH a b n
  have pos : 0 < k := by unfold k; positivity
  have le : dimH a b n ≤ n := by
    have := NeZero.pos n
    unfold dimH
    split_ifs <;> omega
  have dich (y : RingWord n) : degreeAt g y = 0 ∨ degreeAt g y = k := by
    by_cases h : Nonempty (Fiber g y)
    · obtain ⟨⟨x,rfl⟩⟩ := h
      exact .inr (affImage d a b x)
    · exact .inl (Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h))
  have eq (j : ℕ) : hist g n j =
      ∑ y : RingWord n, if degreeAt g y = j then (1:ℕ) else 0 := by
    simp only [hist, Finset.sum_boole, Nat.cast_id]
  have imageCount : hist g n k = 2^(n-dimH a b n) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [eq, Finset.mul_sum]
    change _ = 2^dimH a b n * _
    rw [← pow_add, Nat.add_sub_of_le le, ← totalDegree g n]
    apply Finset.sum_congr rfl
    intro y _
    rcases dich y with h|h <;> simp [h, Nat.ne_of_lt pos]
  refine ⟨le,imageCount,?_,?_⟩
  · have sum : hist g n 0 + hist g n k = 2^n := by
      rw [eq, eq, ← Finset.sum_add_distrib]
      calc
        _ = ∑ _ : RingWord n, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro y _
          rcases dich y with h|h <;> simp [h, Nat.ne_of_lt pos, Nat.ne_of_gt pos]
        _ = _ := by simp [RingWord, ZMod.card]
    rw [imageCount] at sum
    exact Nat.eq_sub_of_add_eq sum
  · intro j hj hk
    rw [hist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ e
    exact (dich y).elim (fun h => hj (e.symm.trans h)) (fun h => hk (e.symm.trans h))

end PAP01
#print PAP01.aff
#print PAP01.dimH
#print PAP01.affineLaw
#print axioms PAP01.affineLaw
#print PAP01.affineCodes
#print axioms PAP01.affineCodes
#print PAP01.linStep
#print PAP01.fc
#print PAP01.zerosFollow
#print axioms PAP01.zerosFollow
#print PAP01.fixedTable
#print axioms PAP01.fixedTable
#print PAP01.zeroCard
#print axioms PAP01.zeroCard
#print PAP01.shiftWord
#print PAP01.translateEquiv
#print axioms PAP01.translateEquiv
#print PAP01.affImage
#print axioms PAP01.affImage
#print PAP01.affineHist
#print axioms PAP01.affineHist
