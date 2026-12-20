import Reduction
import Mathlib.Tactic.NormNum
namespace PAP01
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
open Matrix Polynomial Function

-- Structural enumeration avoids reduction of powersets and quotient-backed Finsets.
local instance (priority := 2000) sumAllTriple {A B : Type} (p : A ⊕ B → Prop)
    [d₁ : Decidable (∀ a, p (.inl a))] [d₂ : Decidable (∀ b, p (.inr b))] :
    Decidable (∀ i, p i) :=
  match d₁,d₂ with
  | isTrue f,isTrue g => isTrue (fun i => by cases i with
    | inl a => exact f a
    | inr b => exact g b)
  | isFalse f,_ => isFalse (fun h => f (fun a => h (.inl a)))
  | _,isFalse g => isFalse (fun h => g (fun b => h (.inr b)))

abbrev TripleIndex (L : Type) := Fin 12 ⊕ (L ⊕ Fin 6)

theorem trimThree {L : Type} [Fintype L] [DecidableEq L] (M : Sq (TripleIndex L))
    (h : ∀ i j, M i (.inl j) = 0)
    (e : ∀ i j, M (.inr (.inr i)) j = 0) :
    M.charpoly = X^18 * (leftBlock (rightBlock M)).charpoly := by
  have hl : leftBlock M = 0 := by ext i j; exact h _ _
  have hr : rightBlock (rightBlock M) = 0 := by ext i j; exact e _ _
  rw [upper M (by intro j i; exact h _ _), hl,
    upper (rightBlock M) (by intro j i; exact e _ _), hr]
  simp only [Matrix.charpoly_zero, Fintype.card_fin]
  ring

def swapTwo : Sq (Fin 2) := !![0,1;1,0]
def turnThree : Sq (Fin 3) := !![0,1,0;0,0,1;1,0,0]

theorem swapCP : swapTwo.charpoly = X^2-1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  norm_num [Matrix.charmatrix_apply, diagonal_apply, swapTwo]
  ring

theorem turnCP : turnThree.charpoly = X^3-1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  change (X-C 0)*(X-C 0)*(X-C 0) - (X-C 0)*(0-C 1)*(0-C 0)
    - (0-C 1)*(0-C 0)*(X-C 0) + (0-C 1)*(0-C 1)*(0-C 1)
    + (0-C 0)*(0-C 0)*(0-C 0) - (0-C 0)*(X-C 0)*(0-C 1) = (X^3-1 : Polynomial ℤ)
  simp only [map_zero, map_one]
  ring

abbrev TA := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)
abbrev TB := Fin 3 ⊕ Fin 3
def initialT : Fin 12 → Fin 3 → Pair :=
  ![![(false,false),(false,true),(true,true)],
    ![(false,false),(true,true),(false,true)],
    ![(false,true),(false,false),(true,true)],
    ![(false,true),(true,true),(false,false)],
    ![(true,true),(false,false),(false,true)],
    ![(true,true),(false,true),(false,false)],
    ![(false,true),(true,false),(true,true)],
    ![(false,true),(true,true),(true,false)],
    ![(true,false),(false,true),(true,true)],
    ![(true,false),(true,true),(false,true)],
    ![(true,true),(false,true),(true,false)],
    ![(true,true),(true,false),(false,true)]]
def terminalT : Fin 6 → Fin 3 → Pair :=
  ![![(false,false),(true,false),(true,true)],
    ![(false,false),(true,true),(true,false)],
    ![(true,false),(false,false),(true,true)],
    ![(true,false),(true,true),(false,false)],
    ![(true,true),(false,false),(true,false)],
    ![(true,true),(true,false),(false,false)]]
def tripleA : TripleIndex TA → Fin 3 → Pair :=
  Sum.elim initialT (Sum.elim (Sum.elim ![![(false,false),(false,true),(true,false)],
    ![(false,false),(true,false),(false,true)]] (Sum.elim ![![(false,true),(false,false),(true,false)],
    ![(true,false),(false,false),(false,true)]] ![![(false,true),(true,false),(false,false)],
    ![(true,false),(false,true),(false,false)]])) terminalT)
def tripleB : TripleIndex TB → Fin 3 → Pair :=
  Sum.elim initialT (Sum.elim (Sum.elim ![![(false,false),(false,true),(true,false)],
    ![(true,false),(false,false),(false,true)],
    ![(false,true),(true,false),(false,false)]] ![![(false,false),(true,false),(false,true)],
    ![(true,false),(false,true),(false,false)],
    ![(false,true),(false,false),(true,false)]]) terminalT)
theorem tripleApoly :
    (Q gA 3).charpoly = X^18 * (X^2-1)^3 := by
  have size : Fintype.card (TripleIndex TA) = (4 : ℕ).descFactorial 3 := by
    simp [TripleIndex, TA]
  have ok : ∀ i a b, tripleA i a = tripleA i b → a = b := by decide +kernel
  have uniq : ∀ i j, (∀ a, tripleA i a = tripleA j a) → i = j := by decide +kernel
  have h : ∀ i j, tab gA tripleA i (.inl j) = 0 := by decide +kernel
  have e : ∀ i j, tab gA tripleA (.inr (.inr i)) j = 0 := by decide +kernel
  have mid : leftBlock (rightBlock (tab gA tripleA)) =
      fromBlocks swapTwo 0 0 (fromBlocks swapTwo 0 0 swapTwo) := by
    exact Matrix.ext (by decide +kernel)
  rw [cpTab gA tripleA size ok uniq, trimThree _ h e, mid,
    charpoly_fromBlocks_zero₂₁, charpoly_fromBlocks_zero₂₁, swapCP]
  ring

theorem tripleBpoly :
    (Q gB 3).charpoly = X^18 * (X^3-1)^2 := by
  have size : Fintype.card (TripleIndex TB) = (4 : ℕ).descFactorial 3 := by
    simp [TripleIndex, TB]
  have ok : ∀ i a b, tripleB i a = tripleB i b → a = b := by decide +kernel
  have uniq : ∀ i j, (∀ a, tripleB i a = tripleB j a) → i = j := by decide +kernel
  have h : ∀ i j, tab gB tripleB i (.inl j) = 0 := by decide +kernel
  have e : ∀ i j, tab gB tripleB (.inr (.inr i)) j = 0 := by decide +kernel
  have mid : leftBlock (rightBlock (tab gB tripleB)) =
      fromBlocks turnThree 0 0 turnThree := by
    exact Matrix.ext (by decide +kernel)
  rw [cpTab gB tripleB size ok uniq, trimThree _ h e, mid,
    charpoly_fromBlocks_zero₂₁, turnCP]
  ring

end PAP01
#print PAP01.TripleIndex
#print PAP01.trimThree
#print axioms PAP01.trimThree
#print PAP01.swapTwo
#print PAP01.turnThree
#print PAP01.swapCP
#print axioms PAP01.swapCP
#print PAP01.turnCP
#print axioms PAP01.turnCP
#print PAP01.TA
#print PAP01.TB
#print PAP01.initialT
#print PAP01.terminalT
#print PAP01.tripleA
#print PAP01.tripleB
#print PAP01.tripleApoly
#print axioms PAP01.tripleApoly
#print PAP01.tripleBpoly
#print axioms PAP01.tripleBpoly
