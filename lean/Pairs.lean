import Reduction
import Mathlib.Tactic.NormNum
namespace PAP01
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
open Matrix Polynomial Function

-- Structural enumeration avoids reduction of powersets and quotient-backed Finsets.
local instance (priority := 2000) sumAll {A B : Type} (p : A ⊕ B → Prop)
    [d₁ : Decidable (∀ a, p (.inl a))] [d₂ : Decidable (∀ b, p (.inr b))] :
    Decidable (∀ i, p i) :=
  match d₁,d₂ with
  | isTrue f,isTrue g => isTrue (fun i => by cases i with
    | inl a => exact f a
    | inr b => exact g b)
  | isFalse f,_ => isFalse (fun h => f (fun a => h (.inl a)))
  | _,isFalse g => isFalse (fun h => g (fun b => h (.inr b)))

abbrev Six := Fin 1 ⊕ (Fin 4 ⊕ Fin 1)
def normal : Six → Fin 2 → Pair :=
  Sum.elim (fun _ => ![(false,true),(true,true)]) (Sum.elim
    ![![(false,false),(false,true)], ![(false,false),(true,false)],
      ![(false,false),(true,true)], ![(false,true),(true,false)]]
    (fun _ => ![(true,false),(true,true)]))
def backwards (i : Six) : Fin 2 → Pair := ![normal i 1,normal i 0]
def pairs : Six ⊕ Six → Fin 2 → Pair := Sum.elim normal backwards

def sameDir (g : Mask) : Sq Six := tab g normal
def otherDir (g : Mask) : Sq Six := Matrix.of (fun i j => entry g (normal i) (backwards j))

theorem pairReduction (g : Mask) :
    (Q g 2).charpoly = (sameDir g + otherDir g).charpoly *
      (sameDir g - otherDir g).charpoly := by
  have size : Fintype.card (Six ⊕ Six) = (4 : ℕ).descFactorial 2 := by
    simp [Six]
  have ok : ∀ i a b, pairs i a = pairs i b → a = b := by decide +kernel
  have uniq : ∀ i j, (∀ a, pairs i a = pairs j a) → i = j := by decide +kernel
  have rev (a b : Fin 2 → Pair) :
      entry g ![a 1,a 0] ![b 1,b 0] = entry g a b := by
    simp only [entry, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, and_comm]
  have eq : tab g pairs =
      fromBlocks (sameDir g) (otherDir g) (otherDir g) (sameDir g) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · change entry g (backwards i) (normal j) = entry g (normal i) (backwards j)
      have hj : normal j = ![backwards j 1,backwards j 0] := by
        funext r; fin_cases r <;> rfl
      conv => lhs; rw [hj]
      exact rev _ _
    · exact rev _ _
  rw [cpTab g pairs size ok uniq, eq, splitRev]

def core (A : Sq Six) := leftBlock (rightBlock A)

theorem trim (M : Sq Six)
    (h : ∀ i, M i (.inl 0) = 0)
    (e : ∀ i, M (.inr (.inr 0)) i = 0) :
    M.charpoly = X * ((core M).charpoly * X) := by
  have hl : leftBlock M = 0 := by ext i j; fin_cases j; exact h _
  have hr : rightBlock (rightBlock M) = 0 := by ext i j; fin_cases i; exact e _
  rw [upper M (by intro j i; fin_cases i; exact h _), hl,
    upper (rightBlock M) (by intro j i; fin_cases j; exact e _), hr]
  simp [Matrix.charpoly_zero, core]

noncomputable def minor3 (a b c d e f g h i : Polynomial ℤ) :=
  a*e*i - a*f*h - b*d*i + b*f*g + c*d*h - c*e*g

theorem expand4 (M : Matrix (Fin 4) (Fin 4) (Polynomial ℤ))
    (h₂ : M 0 2 = 0) (h₃ : M 0 3 = 0) :
    M.det = M 0 0 * minor3 (M 1 1) (M 1 2) (M 1 3)
                            (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)
          - M 0 1 * minor3 (M 1 0) (M 1 2) (M 1 3)
                            (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3) := by
  have sum4 (f : Fin 4 → Polynomial ℤ) :
      ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fintype.sum_unique]
    rfl
  rw [Matrix.det_succ_row_zero, sum4]
  simp only [h₂,h₃,mul_zero,zero_mul,add_zero,Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    one_mul, neg_mul, ← sub_eq_add_neg, Matrix.det_fin_three]
  rfl

def matAPlus : Sq (Fin 4) := !![0,2,0,0;1,0,0,0;1,0,0,0;0,0,1,1]

theorem calcAPlus : (sameDir gA + otherDir gA).charpoly = X * ((X*(X-1)*(X^2-2)) * X) := by
  have h : ∀ i, (sameDir gA + otherDir gA) i (.inl 0) = 0 := by decide +kernel
  have e : ∀ i, (sameDir gA + otherDir gA) (.inr (.inr 0)) i = 0 := by decide +kernel
  have eq : core (sameDir gA + otherDir gA) = matAPlus := by exact Matrix.ext (by decide +kernel)
  rw [trim _ h e, eq]
  have h₂ : matAPlus.charmatrix 0 2 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have h₃ : matAPlus.charmatrix 0 3 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have calcDet : matAPlus.charpoly = X*(X-1)*(X^2-2) := by
    rw [Matrix.charpoly, expand4 _ h₂ h₃]
    change (X-C (0 : ℤ)) * minor3
        (X-C (0 : ℤ)) (0-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (0 : ℤ)) (X-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (0 : ℤ)) (0-C (1 : ℤ)) (X-C (1 : ℤ))
      - (0-C (2 : ℤ)) * minor3
        (0-C (1 : ℤ)) (0-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (1 : ℤ)) (X-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (0 : ℤ)) (0-C (1 : ℤ)) (X-C (1 : ℤ)) = _
    norm_num [minor3]
    ring
  rw [calcDet]

def matAMinus : Sq (Fin 4) := !![0,0,0,0;1,0,0,0;1,0,0,0;0,0,1,-1]

theorem calcAMinus : (sameDir gA - otherDir gA).charpoly = X * ((X^3*(X+1)) * X) := by
  have h : ∀ i, (sameDir gA - otherDir gA) i (.inl 0) = 0 := by decide +kernel
  have e : ∀ i, (sameDir gA - otherDir gA) (.inr (.inr 0)) i = 0 := by decide +kernel
  have eq : core (sameDir gA - otherDir gA) = matAMinus := by exact Matrix.ext (by decide +kernel)
  rw [trim _ h e, eq]
  have h₂ : matAMinus.charmatrix 0 2 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have h₃ : matAMinus.charmatrix 0 3 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have calcDet : matAMinus.charpoly = X^3*(X+1) := by
    rw [Matrix.charpoly, expand4 _ h₂ h₃]
    change (X-C (0 : ℤ)) * minor3
        (X-C (0 : ℤ)) (0-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (0 : ℤ)) (X-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (0 : ℤ)) (0-C (1 : ℤ)) (X-C (-1 : ℤ))
      - (0-C (0 : ℤ)) * minor3
        (0-C (1 : ℤ)) (0-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (1 : ℤ)) (X-C (0 : ℤ)) (0-C (0 : ℤ))
        (0-C (0 : ℤ)) (0-C (1 : ℤ)) (X-C (-1 : ℤ)) = _
    norm_num [minor3]
    ring
  rw [calcDet]

def matBPlus : Sq (Fin 4) := !![0,2,0,0;0,0,1,1;0,0,1,1;1,0,0,0]

theorem calcBPlus : (sameDir gB + otherDir gB).charpoly = X * ((X*(X^3-X^2-2)) * X) := by
  have h : ∀ i, (sameDir gB + otherDir gB) i (.inl 0) = 0 := by decide +kernel
  have e : ∀ i, (sameDir gB + otherDir gB) (.inr (.inr 0)) i = 0 := by decide +kernel
  have eq : core (sameDir gB + otherDir gB) = matBPlus := by exact Matrix.ext (by decide +kernel)
  rw [trim _ h e, eq]
  have h₂ : matBPlus.charmatrix 0 2 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have h₃ : matBPlus.charmatrix 0 3 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have calcDet : matBPlus.charpoly = X*(X^3-X^2-2) := by
    rw [Matrix.charpoly, expand4 _ h₂ h₃]
    change (X-C (0 : ℤ)) * minor3
        (X-C (0 : ℤ)) (0-C (1 : ℤ)) (0-C (1 : ℤ))
        (0-C (0 : ℤ)) (X-C (1 : ℤ)) (0-C (1 : ℤ))
        (0-C (0 : ℤ)) (0-C (0 : ℤ)) (X-C (0 : ℤ))
      - (0-C (2 : ℤ)) * minor3
        (0-C (0 : ℤ)) (0-C (1 : ℤ)) (0-C (1 : ℤ))
        (0-C (0 : ℤ)) (X-C (1 : ℤ)) (0-C (1 : ℤ))
        (0-C (1 : ℤ)) (0-C (0 : ℤ)) (X-C (0 : ℤ)) = _
    norm_num [minor3]
    ring
  rw [calcDet]

def matBMinus : Sq (Fin 4) := !![0,0,0,0;0,0,1,-1;0,0,1,-1;1,0,0,0]

theorem calcBMinus : (sameDir gB - otherDir gB).charpoly = X * ((X^3*(X-1)) * X) := by
  have h : ∀ i, (sameDir gB - otherDir gB) i (.inl 0) = 0 := by decide +kernel
  have e : ∀ i, (sameDir gB - otherDir gB) (.inr (.inr 0)) i = 0 := by decide +kernel
  have eq : core (sameDir gB - otherDir gB) = matBMinus := by exact Matrix.ext (by decide +kernel)
  rw [trim _ h e, eq]
  have h₂ : matBMinus.charmatrix 0 2 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have h₃ : matBMinus.charmatrix 0 3 = 0 := by
    change (0 - C (0 : ℤ) : Polynomial ℤ) = 0
    simp
  have calcDet : matBMinus.charpoly = X^3*(X-1) := by
    rw [Matrix.charpoly, expand4 _ h₂ h₃]
    change (X-C (0 : ℤ)) * minor3
        (X-C (0 : ℤ)) (0-C (1 : ℤ)) (0-C (-1 : ℤ))
        (0-C (0 : ℤ)) (X-C (1 : ℤ)) (0-C (-1 : ℤ))
        (0-C (0 : ℤ)) (0-C (0 : ℤ)) (X-C (0 : ℤ))
      - (0-C (0 : ℤ)) * minor3
        (0-C (0 : ℤ)) (0-C (1 : ℤ)) (0-C (-1 : ℤ))
        (0-C (0 : ℤ)) (X-C (1 : ℤ)) (0-C (-1 : ℤ))
        (0-C (1 : ℤ)) (0-C (0 : ℤ)) (X-C (0 : ℤ)) = _
    norm_num [minor3]
    ring
  rw [calcDet]

theorem pairApoly : (Q gA 2).charpoly = X^8*(X^2-1)*(X^2-2) := by
  rw [pairReduction, calcAPlus, calcAMinus]
  ring

theorem pairBpoly : (Q gB 2).charpoly = X^8*(X-1)*(X^3-X^2-2) := by
  rw [pairReduction, calcBPlus, calcBMinus]
  ring

end PAP01
#print PAP01.Six
#print PAP01.normal
#print PAP01.backwards
#print PAP01.pairs
#print PAP01.sameDir
#print PAP01.otherDir
#print PAP01.pairReduction
#print axioms PAP01.pairReduction
#print PAP01.core
#print PAP01.trim
#print axioms PAP01.trim
#print PAP01.minor3
#print PAP01.expand4
#print axioms PAP01.expand4
#print PAP01.matAPlus
#print PAP01.calcAPlus
#print axioms PAP01.calcAPlus
#print PAP01.matAMinus
#print PAP01.calcAMinus
#print axioms PAP01.calcAMinus
#print PAP01.matBPlus
#print PAP01.calcBPlus
#print axioms PAP01.calcBPlus
#print PAP01.matBMinus
#print PAP01.calcBMinus
#print axioms PAP01.calcBMinus
#print PAP01.pairApoly
#print axioms PAP01.pairApoly
#print PAP01.pairBpoly
#print axioms PAP01.pairBpoly
