import Affine
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.FieldDivision
namespace PAP01
open Polynomial
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

abbrev Binary := ZMod 2
def enc (x : Bool) : Binary := if x then 1 else 0
def bitEquiv : Bool ≃ Binary where
  toFun := enc
  invFun x := decide (x = 1)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

abbrev Space (n : ℕ) := ZMod n → Binary
def linearPart (a b : Bool) (n : ℕ) [NeZero n] : Space n →ₗ[Binary] Space n where
  toFun x i := x (i-1) + enc a * x i + enc b * x (i+1)
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring
  map_smul' t x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def kerEquiv (a b : Bool) (n : ℕ) [NeZero n] :
    Fiber (aff false a b) (fun _ : ZMod n => false) ≃ ↥(LinearMap.ker (linearPart a b n)) := by
  apply Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (ZMod n)) bitEquiv)
  intro x
  rw [LinearMap.mem_ker, funext_iff, funext_iff]
  apply forall_congr'
  intro i
  exact (by decide +kernel : ∀ a b l c r : Bool, law (aff false a b) l c r = false ↔
    enc l + enc a * enc c + enc b * enc r = 0) a b (x (i-1)) (x i) (x (i+1))

theorem dimKer (a b : Bool) (n : ℕ) [NeZero n] :
    Module.finrank Binary (LinearMap.ker (linearPart a b n)) = dimH a b n := by
  classical
  apply Nat.pow_right_injective (a:=2) le_rfl
  have e := zeroCard a b n
  rw [degreeAt, Fintype.card_congr (kerEquiv a b n), Module.card_eq_pow_finrank (K:=Binary),
    show Fintype.card Binary = 2 from ZMod.card 2] at e
  exact e

def uniformLoss (g : Mask) (n : ℕ) [NeZero n] : ℝ :=
  ∑ x : RingWord n, (1 / (2:ℝ)^n) *
    (-Real.logb 2 ((1 / (2:ℝ)^n) / (degreeAt g (globalMap g x) / (2:ℝ)^n)))

theorem affineEntropy (d a b : Bool) (n : ℕ) [NeZero n] :
    uniformLoss (aff d a b) n = dimH a b n := by
  have ratio (x : RingWord n) : (1 / (2:ℝ)^n) /
      (degreeAt (aff d a b) (globalMap (aff d a b) x) / (2:ℝ)^n) = ((2:ℝ)^dimH a b n)⁻¹ := by
    rw [affImage]
    push_cast
    field_simp
  simp only [uniformLoss, ratio, Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one, neg_neg,
    Finset.sum_const, Finset.card_univ, RingWord, Fintype.card_fun, ZMod.card,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

abbrev Poly := Polynomial Binary
def symbolP (a b : Bool) : Poly := 1 + C (enc a) * X + C (enc b) * X^2
def cycleP (n : ℕ) : Poly := X^n-1
def thirdP : Poly := 1+X+X^2

theorem cycleDeg (n : ℕ) : (cycleP n).natDegree = n := by
  simpa [cycleP] using (natDegree_X_pow_sub_C (n:=n) (r:=(1:Binary)))

theorem cycleNonzero (n : ℕ) (hn : 0 < n) : cycleP n ≠ 0 := by
  simpa [cycleP] using (X_pow_sub_C_ne_zero hn (1:Binary))

theorem cycleMul (m q : ℕ) : cycleP m ∣ cycleP (m*q) := by
  induction q with
  | zero => simp [cycleP]
  | succ q ih =>
    rw [show cycleP (m*(q+1)) = X^m * cycleP (m*q) + cycleP m by
      unfold cycleP; rw [Nat.mul_succ,pow_add]; ring]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

theorem cycleRem {D : Poly} {m n : ℕ} (u : D ∣ cycleP m) (v : D ∣ cycleP n) :
    D ∣ cycleP (n%m) := by
  have h : cycleP (n%m) = cycleP n - X^(n%m)*cycleP (m*(n/m)) := by
    have eq : (X:Poly)^n = X^(n%m)*X^(m*(n/m)) := by rw [← pow_add, Nat.mod_add_div]
    unfold cycleP
    rw [eq]
    ring
  rw [h]
  exact dvd_sub v (dvd_mul_of_dvd_right (u.trans (cycleMul _ _)) _)

theorem exactDeg (p q r : Poly) (hr : r ≠ 0) (hp : r ∣ p) (hq : r ∣ q)
    (hd : ∀ D : Poly, D ∣ p → D ∣ q → D ∣ r) :
    (EuclideanDomain.gcd p q).natDegree = r.natDegree := by
  have u := hd _ (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q)
  exact le_antisymm (natDegree_le_of_dvd u hr)
    (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hp hq) (ne_zero_of_dvd_ne_zero hr u))

theorem wholeDeg {p q : Poly} (hp : p ≠ 0) (h : p ∣ q) :
    (EuclideanDomain.gcd p q).natDegree = p.natDegree :=
  exactDeg p q p hp (dvd_refl _) h (fun _ v _ => v)

theorem thirdDiv : thirdP ∣ cycleP 3 := by
  exact ⟨X-1, by unfold thirdP cycleP; ring⟩

theorem thirdDeg : thirdP.natDegree = 2 := by
  unfold thirdP
  rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_add_eq_right_of_natDegree_lt] <;> simp

theorem negOne : (-1:Poly) = 1 := by
  simpa only [map_neg, map_one] using congrArg (C : Binary → Poly) (by decide +kernel : (-1:Binary) = 1)

theorem thirdCoprime {n : ℕ} (hn : ¬ 3 ∣ n) :
    (EuclideanDomain.gcd thirdP (cycleP n)).natDegree = 0 := by
  refine (exactDeg thirdP (cycleP n) 1 one_ne_zero (one_dvd _) (one_dvd _) ?_).trans natDegree_one
  intro D h v
  have w := h.trans thirdDiv
  have r := cycleRem w v
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  have t : D ∣ cycleP 1 := by
    rcases (show n%3=1 ∨ n%3=2 by omega) with e|e
    · rwa [e] at r
    · rw [e] at r
      rw [show cycleP 1 = cycleP 3 - X*cycleP 2 by unfold cycleP; ring]
      exact dvd_sub w (dvd_mul_of_dvd_right r _)
  have eq : (1:Poly) = thirdP - X*cycleP 1 := by
    unfold thirdP cycleP
    rw [sub_eq_add_neg (X^1), negOne]
    ring
  rw [eq]
  exact dvd_sub h (dvd_mul_of_dvd_right t _)

theorem cycleFactor {m n : ℕ} (h : m ∣ n) : cycleP m ∣ cycleP n := by
  obtain ⟨q,rfl⟩ := h
  exact cycleMul m q

theorem degreeGCD (a b : Bool) (n : ℕ) [NeZero n] :
    (EuclideanDomain.gcd (symbolP a b) (cycleP n)).natDegree = dimH a b n := by
  cases a <;> cases b
  · rw [show symbolP false false = 1 by simp [symbolP,enc],
      wholeDeg one_ne_zero (one_dvd _)]
    exact natDegree_one
  · rw [show symbolP false true = cycleP 2 by
      simp [symbolP,enc,cycleP,sub_eq_add_neg,negOne,add_comm]]
    by_cases h : 2 ∣ n
    · rw [wholeDeg (cycleNonzero _ (by decide)) (cycleFactor h), cycleDeg]
      simp [dimH,h]
    · have e : n%2=1 := by rw [Nat.dvd_iff_mod_eq_zero] at h; omega
      have d := exactDeg (cycleP 2) (cycleP n) (cycleP 1) (cycleNonzero 1 (by decide))
        (cycleFactor (one_dvd _)) (cycleFactor (one_dvd _)) (fun D u v => e ▸ cycleRem u v)
      rw [d,cycleDeg]
      simp [dimH,h]
  · rw [show symbolP true false = cycleP 1 by
      simp [symbolP,enc,cycleP,sub_eq_add_neg,negOne,add_comm],
      wholeDeg (cycleNonzero _ (by decide)) (cycleFactor (one_dvd _)), cycleDeg]
    rfl
  · rw [show symbolP true true = thirdP by simp [symbolP,enc,thirdP]]
    by_cases h : 3 ∣ n
    · have hn : thirdP ≠ 0 := ne_zero_of_dvd_ne_zero (cycleNonzero _ (by decide)) thirdDiv
      rw [wholeDeg hn (thirdDiv.trans (cycleFactor h)), thirdDeg]
      simp [dimH,h]
    · rw [thirdCoprime h]
      simp [dimH,h]

theorem affineKernel (a b : Bool) (n : ℕ) [NeZero n] :
    Module.finrank Binary (LinearMap.ker (linearPart a b n)) =
    (EuclideanDomain.gcd (symbolP a b) (cycleP n)).natDegree :=
  (dimKer a b n).trans (degreeGCD a b n).symm
end
end PAP01
#print PAP01.Binary
#print PAP01.enc
#print PAP01.bitEquiv
#print axioms PAP01.bitEquiv
#print PAP01.Space
#print PAP01.linearPart
#print PAP01.kerEquiv
#print axioms PAP01.kerEquiv
#print PAP01.dimKer
#print axioms PAP01.dimKer
#print PAP01.uniformLoss
#print PAP01.affineEntropy
#print axioms PAP01.affineEntropy
#print PAP01.Poly
#print PAP01.symbolP
#print PAP01.cycleP
#print PAP01.thirdP
#print PAP01.cycleDeg
#print axioms PAP01.cycleDeg
#print PAP01.cycleNonzero
#print axioms PAP01.cycleNonzero
#print PAP01.cycleMul
#print axioms PAP01.cycleMul
#print PAP01.cycleRem
#print axioms PAP01.cycleRem
#print PAP01.exactDeg
#print axioms PAP01.exactDeg
#print PAP01.wholeDeg
#print axioms PAP01.wholeDeg
#print PAP01.thirdDiv
#print axioms PAP01.thirdDiv
#print PAP01.thirdDeg
#print axioms PAP01.thirdDeg
#print PAP01.negOne
#print axioms PAP01.negOne
#print PAP01.thirdCoprime
#print axioms PAP01.thirdCoprime
#print PAP01.cycleFactor
#print axioms PAP01.cycleFactor
#print PAP01.degreeGCD
#print axioms PAP01.degreeGCD
#print PAP01.affineKernel
#print axioms PAP01.affineKernel
