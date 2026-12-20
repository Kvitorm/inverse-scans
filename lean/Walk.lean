import Scan
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

namespace PAP01
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
open Matrix Function

abbrev Vertex (k : ℕ) := Fin k ↪ Pair
abbrev RingWord (n : ℕ) := ZMod n → Bool
variable {n k : ℕ} [NeZero n]

def globalMap (g : Mask) (x : RingWord n) : RingWord n :=
  fun j => law g (x (j-1)) (x j) (x (j+1))

abbrev Fiber (g : Mask) (y : RingWord n) := {x : RingWord n // globalMap g x = y}

def boundary (x : RingWord n) (j : ZMod n) : Pair := (x j,x (j+1))

def labels (n : ℕ) [NeZero n] : RingWord n ≃ (Fin n → Bool) where
  toFun y i := y (-(i.val : ZMod n))
  invFun w j := w ⟨(-j).val, ZMod.val_lt _⟩
  left_inv y := by funext j; simp
  right_inv w := by
    funext i
    apply congrArg w
    apply Fin.ext
    simp [ZMod.val_natCast_of_lt i.isLt]

def orbit (g : Mask) (y : RingWord n) (a : Pair) : ℕ → Pair
  | 0 => a
  | m+1 => step g (y (-(m : ZMod n))) (orbit g y a m)

omit [NeZero n] in
theorem along (g : Mask) (y : RingWord n) (a : Pair) (m d : ℕ) :
    follow g d (orbit g y a m) (fun i => y (-((m+i.val : ℕ) : ZMod n))) =
    orbit g y a (m+d) := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [follow]
    change follow g d (orbit g y a (m+1)) (fun i => y (-((m+i.succ.val : ℕ) : ZMod n))) = _
    simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1, Nat.add_right_comm m 1] using ih (m+1)

theorem oneTurn (g : Mask) (y : RingWord n) (a : Pair) :
    follow g n a (labels n y) = orbit g y a n := by
  simpa [labels, orbit] using along g y a 0 n

omit [NeZero n] in
theorem propagate (g : Mask) (y : RingWord n) (x : Fiber g y) (m : ℕ) :
    orbit g y (boundary x.val 0) m = boundary x.val (-(m : ZMod n)) := by
  induction m with
  | zero => simp [orbit]
  | succ m ih =>
    rw [orbit, ih]
    let j : ZMod n := -(m : ZMod n)
    have h := (inverseRule g (x.val (j-1)) (x.val j) (x.val (j+1)) (y j)).1.mp
      (congrFun x.property j)
    have e : -((↑(m+1 : ℕ)) : ZMod n) = j-1 := by simp [j, sub_eq_add_neg, add_comm]
    rw [e]
    change step g (y j) (x.val j,x.val (j+1)) = (x.val (j-1),x.val (j-1+1))
    rw [h, sub_add_cancel]

abbrev Fixed (g : Mask) (y : RingWord n) :=
  {a : Pair // follow g n a (labels n y) = a}

def atSite (g : Mask) (y : RingWord n) (a : Fixed g y) (j : ZMod n) : Pair :=
  orbit g y a.val (-j).val

theorem siteStep (g : Mask) (y : RingWord n) (a : Fixed g y) (j : ZMod n) :
    atSite g y a (j-1) = step g (y j) (atSite g y a j) := by
  have loop : orbit g y a.val n = a.val := (oneTurn _ _ _).symm.trans a.property
  have key : -(j-1) = (((-j).val + 1 : ℕ) : ZMod n) := by
    simp [sub_eq_add_neg, add_comm]
  have h := ZMod.val_lt (-j)
  have lift : orbit g y a.val (-(j-1)).val = orbit g y a.val ((-j).val+1) := by
    rw [key]
    by_cases e : (-j).val+1 = n
    · rw [e, ZMod.natCast_self, ZMod.val_zero, loop, orbit]
    · rw [ZMod.val_natCast_of_lt (by omega)]
  unfold atSite
  rw [lift, orbit, ZMod.natCast_zmod_val, neg_neg]

def recover (g : Mask) (y : RingWord n) (a : Fixed g y) : RingWord n :=
  fun j => (atSite g y a j).1

theorem overlap (g : Mask) (y : RingWord n) (a : Fixed g y) (j : ZMod n) :
    boundary (recover g y a) j = atSite g y a j := by
  have h := congrArg Prod.snd (siteStep g y a (j+1))
  rw [add_sub_cancel_right] at h
  exact Prod.ext rfl h.symm

theorem recoverOK (g : Mask) (y : RingWord n) (a : Fixed g y) :
    globalMap g (recover g y a) = y := by
  funext j
  apply (inverseRule g _ _ _ _).1.mpr
  have q := (siteStep g y a j).symm
  rw [← overlap g y a j, ← overlap g y a (j-1)] at q
  simpa only [boundary, sub_add_cancel] using q

def fiberEquiv (g : Mask) (y : RingWord n) : Fiber g y ≃ Fixed g y where
  toFun x := ⟨boundary x.val 0, by
    rw [oneTurn, propagate]
    simp⟩
  invFun a := ⟨recover g y a, recoverOK g y a⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    change (orbit g y (boundary x.val 0) (-j).val).1 = x.val j
    rw [propagate, ZMod.natCast_zmod_val, neg_neg]
    rfl
  right_inv a := by
    apply Subtype.ext
    change boundary (recover g y a) 0 = a.val
    rw [overlap]
    simp [atSite, orbit]

def Ends (g : Mask) {d : ℕ} (w : Fin d → Bool) (a b : Vertex k) :=
  ∀ i, follow g d (a i) w = b i
instance (g : Mask) {d : ℕ} (w : Fin d → Bool) (a b : Vertex k) :
    Decidable (Ends g w a b) := by unfold Ends; infer_instance

abbrev Closed (g : Mask) (k : ℕ) (y : RingWord n) :=
  {a : Vertex k // Ends g (labels n y) a a}

def orderedFixed (g : Mask) (k : ℕ) (y : RingWord n) :
    (Fin k ↪ Fixed g y) ≃ Closed g k y where
  toFun t := ⟨⟨fun i => (t i).val, fun _ _ h => t.injective (Subtype.ext h)⟩,
    fun i => (t i).property⟩
  invFun v := ⟨fun i => ⟨v.val i,v.property i⟩,
    fun _ _ e => v.val.injective (congrArg Subtype.val e)⟩
  left_inv t := by apply Embedding.ext; intro; rfl
  right_inv v := by apply Subtype.ext; apply Embedding.ext; intro; rfl

def walkEquiv (g : Mask) (k : ℕ) (y : RingWord n) :
    (Fin k ↪ Fiber g y) ≃ Closed g k y :=
  (Equiv.embeddingCongr (Equiv.refl _) (fiberEquiv g y)).trans (orderedFixed g k y)

def Goes (g : Mask) (y : Bool) (a b : Vertex k) := ∀ i, step g y (a i) = b i
instance (g : Mask) (y : Bool) (a b : Vertex k) :
    Decidable (Goes g y a b) := by unfold Goes; infer_instance

def Q (g : Mask) (k : ℕ) : Matrix (Vertex k) (Vertex k) ℤ :=
  Matrix.of fun a b => ∑ y : Bool, if Goes g y a b then 1 else 0

theorem Qcard (g : Mask) (a b : Vertex k) :
    Q g k a b = ((Finset.univ.filter (fun y => Goes g y a b)).card : ℤ) := by
  simp only [Q, Matrix.of_apply, Finset.sum_boole]

theorem dimensions (k : ℕ) : Fintype.card (Vertex k) = (4 : ℕ).descFactorial k := by
  simp [Vertex, Pair]

theorem pathSplit (g : Mask) (d : ℕ) (y : Bool) (w : Fin d → Bool) (a b : Vertex k) :
    (∑ c : Vertex k, (if Goes g y a c then (1 : ℤ) else 0) *
      (if Ends g w c b then 1 else 0)) =
    if Ends g (Fin.cons y w) a b then 1 else 0 := by
  have fact : ∀ i, follow g (d+1) (a i) (Fin.cons y w) =
      follow g d (step g y (a i)) w := by intro i; simp [follow]
  split
  next h =>
    let c : Vertex k := ⟨fun i => step g y (a i), by
      intro i j hij
      change step g y (a i) = step g y (a j) at hij
      apply b.injective
      rw [← h i, ← h j, fact, fact, hij]⟩
    have hc : Goes g y a c := fun _ => rfl
    have hw : Ends g w c b := fun i => (fact i).symm.trans (h i)
    rw [Finset.sum_eq_single c]
    · simp [hc, hw]
    · intro v _ ne
      have hn : ¬ Goes g y a v := fun hv => ne (Embedding.ext (fun i => (hv i).symm))
      simp [hn]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : Goes g y a c
    · have hn : ¬ Ends g w c b := by
        intro hw
        apply h
        intro i
        rw [fact, hc i, hw i]
      simp [hn]
    · simp [hc]

theorem powers (g : Mask) (d : ℕ) (a b : Vertex k) :
    (Q g k ^ d) a b =
      ∑ w : Fin d → Bool, if Ends g w a b then (1 : ℤ) else 0 := by
  induction d generalizing a with
  | zero =>
    have e (w : Fin 0 → Bool) : Ends g w a b ↔ a = b :=
      ⟨fun h => Embedding.ext h, by rintro rfl i; rfl⟩
    rw [pow_zero, Matrix.one_apply]
    simp only [e]
    simp
  | succ d ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih]
    simp only [Q, Matrix.of_apply, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun w _ => pathSplit g d y w a b)

def moment (g : Mask) (n k : ℕ) [NeZero n] : ℕ :=
  ∑ y : RingWord n, (Fintype.card (Fiber g y)).descFactorial k

theorem perOutput (g : Mask) (k : ℕ) (y : RingWord n) :
    (∑ a : Vertex k, if Ends g (labels n y) a a then (1 : ℤ) else 0) =
    ((Fintype.card (Fiber g y)).descFactorial k : ℤ) := by
  have e := Fintype.card_congr (walkEquiv g k y)
  rw [Fintype.card_embedding_eq, Fintype.card_fin] at e
  rw [e, Finset.sum_boole]
  exact congrArg (fun r : ℕ => (r : ℤ)) (Fintype.card_subtype _).symm

theorem traceLaw (g : Mask) (n k : ℕ) [NeZero n] :
    (moment g n k : ℤ) = Matrix.trace (Q g k ^ n) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, powers]
  rw [Finset.sum_comm, ← (labels n).sum_comp]
  simp only [perOutput, moment, Nat.cast_sum]


end PAP01
#print PAP01.Vertex
#print PAP01.RingWord
#print PAP01.globalMap
#print PAP01.Fiber
#print PAP01.boundary
#print PAP01.labels
#print PAP01.orbit
#print PAP01.along
#print axioms PAP01.along
#print PAP01.oneTurn
#print axioms PAP01.oneTurn
#print PAP01.propagate
#print axioms PAP01.propagate
#print PAP01.Fixed
#print PAP01.atSite
#print PAP01.siteStep
#print axioms PAP01.siteStep
#print PAP01.recover
#print PAP01.overlap
#print axioms PAP01.overlap
#print PAP01.recoverOK
#print axioms PAP01.recoverOK
#print PAP01.fiberEquiv
#print axioms PAP01.fiberEquiv
#print PAP01.Ends
#print PAP01.Closed
#print PAP01.orderedFixed
#print axioms PAP01.orderedFixed
#print PAP01.walkEquiv
#print axioms PAP01.walkEquiv
#print PAP01.Goes
#print PAP01.Q
#print PAP01.Qcard
#print axioms PAP01.Qcard
#print PAP01.dimensions
#print axioms PAP01.dimensions
#print PAP01.pathSplit
#print axioms PAP01.pathSplit
#print PAP01.powers
#print axioms PAP01.powers
#print PAP01.moment
#print PAP01.perOutput
#print axioms PAP01.perOutput
#print PAP01.traceLaw
#print axioms PAP01.traceLaw
