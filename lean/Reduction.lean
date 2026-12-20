import Walk
namespace PAP01
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
open Matrix Polynomial Function

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
abbrev Sq (I : Type) := Matrix I I ℤ
def leftBlock (M : Sq (I ⊕ J)) := M.submatrix Sum.inl Sum.inl
def rightBlock (M : Sq (I ⊕ J)) := M.submatrix Sum.inr Sum.inr

theorem upper (M : Sq (I ⊕ J)) (h : ∀ j i, M (.inr j) (.inl i) = 0) :
    M.charpoly = (leftBlock M).charpoly * (rightBlock M).charpoly := by
  let B := M.submatrix Sum.inl Sum.inr
  have e : M = fromBlocks (leftBlock M) B 0 (rightBlock M) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact h i j
    · rfl
  exact (congrArg Matrix.charpoly e).trans (charpoly_fromBlocks_zero₂₁ _ _ _)

theorem splitRev (A B : Sq I) :
    (fromBlocks A B B A).charpoly = (A+B).charpoly * (A-B).charpoly := by
  let P := fromBlocks (1 : Sq I) (0 : Sq I) (1 : Sq I) 1
  let T := fromBlocks (1 : Sq I) (0 : Sq I) (-1 : Sq I) 1
  let M := fromBlocks A B B A
  have h : P * T = 1 := by simp [P, T, fromBlocks_multiply]
  have e : T * (M * P) = fromBlocks (A+B) B 0 (A-B) := by
    simp only [T,P,M,fromBlocks_multiply, mul_one, mul_zero, zero_add, add_zero,
      one_mul, zero_mul, neg_mul, sub_eq_add_neg]
    rw [add_comm B A, neg_add_cancel, add_comm (-B)]
  change M.charpoly = _
  rw [← charpoly_fromBlocks_zero₂₁ (A+B) B (A-B), ← e,
    charpoly_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

def gA : Mask := (true,false,true,true)
def gB : Mask := (false,true,true,true)
def flipB (s : Bool) : Bool ≃ Bool where
  toFun a := s ^^ a
  invFun a := s ^^ a
  left_inv a := by cases s <;> cases a <;> decide
  right_inv a := by cases s <;> cases a <;> decide
def flipP (s : Bool) := Equiv.prodCongr (flipB s) (flipB s)
def Conj (g h : Mask) (s t : Bool) :=
  ∀ (y : Bool) (p : Pair), step h (flipB t y) (flipP s p) = flipP s (step g y p)
instance (g h : Mask) (s t : Bool) : Decidable (Conj g h s t) := by
  unfold Conj; infer_instance

theorem representatives : ∀ g : Mask,
    (family (code (law g)) = .startA → ∃ s t, Conj gA g s t) ∧
    (family (code (law g)) = .startB → ∃ s t, Conj gB g s t) := by
  decide +kernel

theorem cpConj {g h : Mask} {s t : Bool} (e : Conj g h s t) (k : ℕ) :
    (Q h k).charpoly = (Q g k).charpoly := by
  let u := Equiv.embeddingCongr (Equiv.refl (Fin k)) (flipP s)
  have same (a b : Vertex k) : Q h k (u a) (u b) = Q g k a b := by
    simp only [Q,Matrix.of_apply]
    rw [← (flipB t).sum_comp]
    apply Finset.sum_congr rfl
    intro y _
    have iffG : Goes h (flipB t y) (u a) (u b) ↔ Goes g y a b := by
      change (∀ i, step h (flipB t y) (flipP s (a i)) = flipP s (b i)) ↔ _
      constructor
      · exact fun r i => (flipP s).injective ((e y (a i)).symm.trans (r i))
      · intro r i
        rw [e y (a i), r i]
    simp only [iffG]
  have re : Matrix.reindex u.symm u.symm (Q h k) = Q g k := by
    ext a b
    exact same a b
  exact (Matrix.charpoly_reindex u.symm (Q h k)).symm.trans (congrArg Matrix.charpoly re)

def entry {k : ℕ} (g : Mask) (a b : Fin k → Pair) : ℤ :=
  (if ∀ i, step g true (a i) = b i then 1 else 0) +
  (if ∀ i, step g false (a i) = b i then 1 else 0)
def tab {k : ℕ} (g : Mask) (v : I → Fin k → Pair) : Sq I :=
  Matrix.of fun i j => entry g (v i) (v j)

theorem cpTab {k : ℕ} (g : Mask) (v : I → Fin k → Pair)
    (sz : Fintype.card I = (4 : ℕ).descFactorial k)
    (ok : ∀ i a b, v i a = v i b → a = b)
    (unique : ∀ i j, (∀ a, v i a = v j a) → i = j) :
    (Q g k).charpoly = (tab g v).charpoly := by
  let u : I → Vertex k := fun i => ⟨v i, fun {a b} => ok i a b⟩
  have hu : Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card u).mpr
    exact ⟨fun i j e => unique i j (fun a => congrArg (fun f : Vertex k => f a) e),
      sz.trans (dimensions k).symm⟩
  let eqv := Equiv.ofBijective u hu
  have re : Matrix.reindex eqv.symm eqv.symm (Q g k) = tab g v := by
    ext i j
    change (∑ y : Bool, if Goes g y (u i) (u j) then (1 : ℤ) else 0) = entry g (v i) (v j)
    rw [Fintype.sum_bool]
    rfl
  exact (Matrix.charpoly_reindex eqv.symm (Q g k)).symm.trans (congrArg Matrix.charpoly re)

theorem quadZero (g : Mask)
    (h : ∀ y, step g y (true,false) = step g y (true,true)) : Q g 4 = 0 := by
  ext a b
  have sur : Surjective a := ((Fintype.bijective_iff_injective_and_card a).mpr
    ⟨a.injective, by simp [Pair]⟩).2
  obtain ⟨i,hi⟩ := sur (true,false)
  obtain ⟨j,hj⟩ := sur (true,true)
  have none (y : Bool) : ¬ Goes g y a b := by
    intro e
    have ij : i = j := b.injective (by rw [← e i, ← e j, hi, hj, h])
    rw [ij, hj] at hi
    contradiction
  simp [Q,none]

theorem quadRep (g : Mask) (h : g = gA ∨ g = gB) :
    (Q g 4).charpoly = X^24 := by
  have e : ∀ y, step g y (true,false) = step g y (true,true) := by
    rcases h with rfl|rfl <;> decide +kernel
  rw [quadZero g e, charpoly_zero, dimensions]
  rfl

end PAP01
#print PAP01.Sq
#print PAP01.leftBlock
#print PAP01.rightBlock
#print PAP01.upper
#print axioms PAP01.upper
#print PAP01.splitRev
#print axioms PAP01.splitRev
#print PAP01.gA
#print PAP01.gB
#print PAP01.flipB
#print PAP01.flipP
#print PAP01.Conj
#print PAP01.representatives
#print axioms PAP01.representatives
#print PAP01.cpConj
#print axioms PAP01.cpConj
#print PAP01.entry
#print PAP01.tab
#print PAP01.cpTab
#print axioms PAP01.cpTab
#print PAP01.quadZero
#print axioms PAP01.quadZero
#print PAP01.quadRep
#print axioms PAP01.quadRep
