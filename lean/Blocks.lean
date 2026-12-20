import Spectrum
namespace PAP01
open Matrix Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev tp (A : Sq I) (n : ℕ) : ℤ := trace (A ^ n)

theorem tpReindex (M : Sq I) (e : I ≃ J) (n : ℕ) :
    tp (reindex e e M) n = tp M n := by
  rw [tp, ← reindexAlgEquiv_apply ℤ ℤ, ← map_pow, reindexAlgEquiv_apply]
  exact e.symm.sum_comp (fun i => (M^n) i i)

theorem tpBlocks (A : Sq I) (B : Matrix I J ℤ) (D : Sq J) (n : ℕ) :
    tp (fromBlocks A B 0 D) n = tp A n + tp D n := by
  have p : ∃ E : Matrix I J ℤ, (fromBlocks A B 0 D)^n = fromBlocks (A^n) E 0 (D^n) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨E,he⟩ := ih
      rw [pow_succ, he, fromBlocks_multiply, pow_succ, pow_succ]
      exact ⟨A^m * B + E * D, by simp⟩
  obtain ⟨E,he⟩ := p
  rw [tp, he, trace, Fintype.sum_sum_type]
  rfl

theorem tpUpper (M : Sq (I ⊕ J)) (n : ℕ) (h : ∀ j i, M (.inr j) (.inl i) = 0) :
    tp M n = tp (leftBlock M) n + tp (rightBlock M) n := by
  let B := M.submatrix Sum.inl Sum.inr
  have e : M = fromBlocks (leftBlock M) B 0 (rightBlock M) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact h i j
    · rfl
  exact (congrArg (fun m => tp m n) e).trans (tpBlocks _ _ _ _)

theorem tpCyclic (A B : Sq I) (n : ℕ) : tp (A*B) n = tp (B*A) n := by
  have aux (j : ℕ) : (A*B)^j * A = A * (B*A)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        Matrix.mul_assoc]
  cases n with
  | zero => simp [tp]
  | succ n =>
    rw [tp, tp, pow_succ, ← Matrix.mul_assoc, aux, trace_mul_cycle, ← pow_succ']

theorem tpSplit (A B : Sq I) (n : ℕ) :
    tp (fromBlocks A B B A) n = tp (A+B) n + tp (A-B) n := by
  let P := fromBlocks (1 : Sq I) (0 : Sq I) (1 : Sq I) 1
  let T := fromBlocks (1 : Sq I) (0 : Sq I) (-1 : Sq I) 1
  let M := fromBlocks A B B A
  have h : P * T = 1 := by simp [P, T, fromBlocks_multiply]
  have e : T * (M * P) = fromBlocks (A+B) B 0 (A-B) := by
    simp only [T,P,M,fromBlocks_multiply, mul_one, mul_zero, zero_add, add_zero,
      one_mul, zero_mul, neg_mul, sub_eq_add_neg]
    rw [add_comm B A, neg_add_cancel, add_comm (-B)]
  change tp M n = _
  rw [← tpBlocks (A+B) B (A-B) n, ← e, tpCyclic, Matrix.mul_assoc, h, Matrix.mul_one]

theorem tpConj {g h : Mask} {s t : Bool} (e : Conj g h s t) (k n : ℕ) :
    tp (Q h k) n = tp (Q g k) n := by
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
  exact (tpReindex (Q h k) u.symm n).symm.trans (congrArg (fun m => tp m n) re)

theorem tpTab {k : ℕ} (n : ℕ) (g : Mask) (v : I → Fin k → Pair)
    (sz : Fintype.card I = (4 : ℕ).descFactorial k)
    (ok : ∀ i a b, v i a = v i b → a = b)
    (unique : ∀ i j, (∀ a, v i a = v j a) → i = j) :
    tp (Q g k) n = tp (tab g v) n := by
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
  exact (tpReindex (Q g k) eqv.symm n).symm.trans (congrArg (fun m => tp m n) re)

-- Structural enumeration avoids reduction of powersets and quotient-backed Finsets.
local instance (priority := 2000) sumAllTrace {A B : Type} (p : A ⊕ B → Prop)
    [d₁ : Decidable (∀ a, p (.inl a))] [d₂ : Decidable (∀ b, p (.inr b))] :
    Decidable (∀ i, p i) :=
  match d₁,d₂ with
  | isTrue f,isTrue g => isTrue (fun i => by cases i with
    | inl a => exact f a
    | inr b => exact g b)
  | isFalse f,_ => isFalse (fun h => f (fun a => h (.inl a)))
  | _,isFalse g => isFalse (fun h => g (fun b => h (.inr b)))

theorem pairTrace (g : Mask) (n : ℕ) :
    tp (Q g 2) n = tp (sameDir g + otherDir g) n +
      tp (sameDir g - otherDir g) n := by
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
  rw [tpTab n g pairs size ok uniq, eq, tpSplit]


theorem tpTrim {L : Type} [DecidableEq L] [Fintype L] (M : Sq (I ⊕ (L ⊕ J)))
    (n : ℕ) [NeZero n] (h : ∀ i j, M i (.inl j) = 0)
    (e : ∀ i j, M (.inr (.inr i)) j = 0) :
    tp M n = tp (leftBlock (rightBlock M)) n := by
  have hl : leftBlock M = 0 := by ext i j; exact h _ _
  have hr : rightBlock (rightBlock M) = 0 := by ext i j; exact e _ _
  rw [tpUpper M n (by intro j i; exact h _ _), hl,
    tpUpper (rightBlock M) n (by intro j i; exact e _ _), hr]
  simp only [tp, zero_pow (NeZero.ne n), trace_zero, zero_add, add_zero]

theorem coreA (n : ℕ) [NeZero n] :
    tp (Q gA 2) n = tp matAPlus n + tp matAMinus n := by
  rw [pairTrace]
  congr 1
  · have h : ∀ i j, (sameDir gA + otherDir gA) i (.inl j) = 0 := by decide +kernel
    have e : ∀ i j, (sameDir gA + otherDir gA) (.inr (.inr i)) j = 0 := by decide +kernel
    have eq : leftBlock (rightBlock (sameDir gA + otherDir gA)) = matAPlus := by
      exact Matrix.ext (by decide +kernel)
    rw [tpTrim _ n h e, eq]
  · have h : ∀ i j, (sameDir gA - otherDir gA) i (.inl j) = 0 := by decide +kernel
    have e : ∀ i j, (sameDir gA - otherDir gA) (.inr (.inr i)) j = 0 := by decide +kernel
    have eq : leftBlock (rightBlock (sameDir gA - otherDir gA)) = matAMinus := by
      exact Matrix.ext (by decide +kernel)
    rw [tpTrim _ n h e, eq]

theorem coreB (n : ℕ) [NeZero n] :
    tp (Q gB 2) n = tp matBPlus n + tp matBMinus n := by
  rw [pairTrace]
  congr 1
  · have h : ∀ i j, (sameDir gB + otherDir gB) i (.inl j) = 0 := by decide +kernel
    have e : ∀ i j, (sameDir gB + otherDir gB) (.inr (.inr i)) j = 0 := by decide +kernel
    have eq : leftBlock (rightBlock (sameDir gB + otherDir gB)) = matBPlus := by
      exact Matrix.ext (by decide +kernel)
    rw [tpTrim _ n h e, eq]
  · have h : ∀ i j, (sameDir gB - otherDir gB) i (.inl j) = 0 := by decide +kernel
    have e : ∀ i j, (sameDir gB - otherDir gB) (.inr (.inr i)) j = 0 := by decide +kernel
    have eq : leftBlock (rightBlock (sameDir gB - otherDir gB)) = matBMinus := by
      exact Matrix.ext (by decide +kernel)
    rw [tpTrim _ n h e, eq]

theorem cyclesA (n : ℕ) [NeZero n] :
    tp (Q gA 3) n = 3 * tp swapTwo n := by
  have size : Fintype.card (TripleIndex TA) = (4 : ℕ).descFactorial 3 := by
    simp [TripleIndex, TA]
  have ok : ∀ i a b, tripleA i a = tripleA i b → a = b := by decide +kernel
  have uniq : ∀ i j, (∀ a, tripleA i a = tripleA j a) → i = j := by decide +kernel
  have h : ∀ i j, tab gA tripleA i (.inl j) = 0 := by decide +kernel
  have e : ∀ i j, tab gA tripleA (.inr (.inr i)) j = 0 := by decide +kernel
  have mid : leftBlock (rightBlock (tab gA tripleA)) =
      fromBlocks swapTwo 0 0 (fromBlocks swapTwo 0 0 swapTwo) := by
    exact Matrix.ext (by decide +kernel)
  rw [tpTab n gA tripleA size ok uniq, tpTrim _ n h e, mid, tpBlocks, tpBlocks]
  ring

theorem cyclesB (n : ℕ) [NeZero n] :
    tp (Q gB 3) n = 2 * tp turnThree n := by
  have size : Fintype.card (TripleIndex TB) = (4 : ℕ).descFactorial 3 := by
    simp [TripleIndex, TB]
  have ok : ∀ i a b, tripleB i a = tripleB i b → a = b := by decide +kernel
  have uniq : ∀ i j, (∀ a, tripleB i a = tripleB j a) → i = j := by decide +kernel
  have h : ∀ i j, tab gB tripleB i (.inl j) = 0 := by decide +kernel
  have e : ∀ i j, tab gB tripleB (.inr (.inr i)) j = 0 := by decide +kernel
  have mid : leftBlock (rightBlock (tab gB tripleB)) =
      fromBlocks turnThree 0 0 turnThree := by
    exact Matrix.ext (by decide +kernel)
  rw [tpTab n gB tripleB size ok uniq, tpTrim _ n h e, mid, tpBlocks]
  ring

end PAP01
#print PAP01.tp
#print PAP01.tpReindex
#print axioms PAP01.tpReindex
#print PAP01.tpBlocks
#print axioms PAP01.tpBlocks
#print PAP01.tpUpper
#print axioms PAP01.tpUpper
#print PAP01.tpCyclic
#print axioms PAP01.tpCyclic
#print PAP01.tpSplit
#print axioms PAP01.tpSplit
#print PAP01.tpConj
#print axioms PAP01.tpConj
#print PAP01.tpTab
#print axioms PAP01.tpTab
#print PAP01.pairTrace
#print axioms PAP01.pairTrace
#print PAP01.tpTrim
#print axioms PAP01.tpTrim
#print PAP01.coreA
#print axioms PAP01.coreA
#print PAP01.coreB
#print axioms PAP01.coreB
#print PAP01.cyclesA
#print axioms PAP01.cyclesA
#print PAP01.cyclesB
#print axioms PAP01.cyclesB
