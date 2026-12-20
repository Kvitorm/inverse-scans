import Moments
namespace PAP01
open Matrix Function
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

variable {n : ℕ} [NeZero n]

def degreeAt (g : Mask) (y : RingWord n) := Fintype.card (Fiber g y)
def hist (g : Mask) (n j : ℕ) [NeZero n] :=
  (Finset.univ.filter (fun y : RingWord n => degreeAt g y = j)).card

def five (g : Mask) (n : ℕ) [NeZero n] :=
  (hist g n 0, hist g n 1, hist g n 2, hist g n 3, hist g n 4)

theorem cap (g : Mask) (h : FamA g ∨ FamB g) (y : RingWord n) :
    degreeAt g y ≤ 3 := by
  have e : moment g n 4 = 0 := h.elim
    (fun a => (momentsA g a n).2.2) (fun b => (momentsB g b n).2.2)
  unfold moment at e
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e y
    (Finset.mem_univ _)
  exact Nat.le_of_lt_succ (Nat.descFactorial_eq_zero_iff_lt.mp z)

theorem outsideHist (g : Mask) (h : FamA g ∨ FamB g) (n j : ℕ) [NeZero n] (hj : 4 ≤ j) :
    hist g n j = 0 := by
  unfold hist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _
  have := cap g h y
  omega

theorem totalDegree (g : Mask) (n : ℕ) [NeZero n] :
    ∑ y : RingWord n, degreeAt g y = 2^n := by
  have e := Fintype.sum_fiberwise (globalMap (n:=n) g) (fun _ => (1:ℕ))
  simpa only [degreeAt, Fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, RingWord, Fintype.card_fun, Fintype.card_bool, ZMod.card] using e

theorem collect (g : Mask) (h : FamA g ∨ FamB g) (n : ℕ) [NeZero n] (f : ℕ → ℕ) :
    (∑ y : RingWord n, f (degreeAt g y)) =
      f 0*hist g n 0 + f 1*hist g n 1 + f 2*hist g n 2 + f 3*hist g n 3 := by
  have eq (j : ℕ) : hist g n j =
      ∑ y : RingWord n, if degreeAt g y = j then (1:ℕ) else 0 := by
    simp only [hist, Finset.sum_boole, Nat.cast_id]
  simp only [eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have le := cap g h y
  generalize degreeAt g y = d at *
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> simp

theorem equations (g : Mask) (h : FamA g ∨ FamB g) (n : ℕ) [NeZero n] :
    hist g n 0 = hist g n 2 + 2*hist g n 3 ∧
    hist g n 1 + 2*hist g n 2 + 3*hist g n 3 = 2^n ∧
    moment g n 2 = 2*hist g n 2 + 6*hist g n 3 ∧
    moment g n 3 = 6*hist g n 3 ∧ hist g n 4 = 0 := by
  have h0 := collect g h n (fun _ => 1)
  simp [RingWord, ZMod.card] at h0
  have h1 := collect g h n (fun d => d)
  rw [totalDegree] at h1
  simp only [zero_mul, one_mul, zero_add] at h1
  have h2 := collect g h n (fun d => d.descFactorial 2)
  have h3 := collect g h n (fun d => d.descFactorial 3)
  change moment g n 2 = 0*hist g n 0 + 0*hist g n 1 + 2*hist g n 2 + 6*hist g n 3 at h2
  change moment g n 3 = 0*hist g n 0 + 0*hist g n 1 + 0*hist g n 2 + 6*hist g n 3 at h3
  simp only [zero_mul, zero_add] at h2 h3
  exact ⟨by omega, h1.symm, h2, h3, outsideHist g h n 4 le_rfl⟩

theorem boundCubic (n : ℕ) (h : 0 < n) : 1+cubicSum n ≤ 2^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 | 2 | 3 => decide +kernel
    | m+4 =>
      have a := ih (m+3) (by omega) (by omega)
      have b := ih (m+1) (by omega) (by omega)
      rw [cubicRec (m+1), show m+1+2=m+3 by rfl, pow_add]
      rw [pow_add] at a b
      norm_num at a b ⊢
      omega

theorem oddA (g : Mask) (h : FamA g) (n : ℕ) [NeZero n] (hn : ¬ 2 ∣ n) :
    five g n = (0,2^n,0,0,0) := by
  obtain ⟨m2,m3,_⟩ := momentsA g h n
  simp only [flag, if_neg hn] at m2 m3
  obtain ⟨a,b,c,d,e⟩ := equations g (.inl h) n
  simp only [five, Prod.mk.injEq]
  omega

theorem evenA (g : Mask) (h : FamA g) (n : ℕ) [NeZero n] (hn : 2 ∣ n) :
    let q := 2^(n/2)
    2 ≤ q ∧ five g n = (q,(q-1)^2,q-2,1,0) := by
  obtain ⟨m2,m3,_⟩ := momentsA g h n
  simp only [flag, if_pos hn] at m2 m3
  obtain ⟨a,b,c,d,e⟩ := equations g (.inl h) n
  let q : ℕ := 2^(n/2)
  have lo : 2 ≤ q := by unfold q; omega
  have sq : q^2 = 2^n := by
    unfold q
    rw [← pow_mul, Nat.div_mul_cancel hn]
  have id : (q-1)^2+2*q=q^2+1 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    rw [hv, Nat.add_sub_cancel_left]
    ring
  change 2 ≤ q ∧ five g n = (q,(q-1)^2,q-2,1,0)
  rw [sq] at id
  change moment g n 2 = 2+2*q at m2
  simp only [five, Prod.mk.injEq]
  omega

theorem allB (g : Mask) (h : FamB g) (n : ℕ) [NeZero n] :
    let e := flag 3 n
    let u := halfB n
    2*u = 1+cubicSum n ∧ 3*e ≤ u ∧ 2*u ≤ 2^n ∧
      five g n = (u-e,2^n-2*u+3*e,u-3*e,e,0) := by
  obtain ⟨m2,m3,_⟩ := momentsB g h n
  obtain ⟨a,b,c,d,e⟩ := equations g (.inr h) n
  have := boundCubic n (NeZero.pos n)
  simp only [halfB, five, Prod.mk.injEq]
  omega

theorem smallA (g : Mask) (h : FamA g) :
    five g 1 = (0,2,0,0,0) ∧ five g 2 = (2,1,0,1,0) := by
  exact ⟨oddA g h 1 (by decide), (evenA g h 2 (by decide)).2⟩

theorem smallB (g : Mask) (h : FamB g) :
    five g 1 = (1,0,1,0,0) ∧ five g 2 = (1,2,1,0,0) := by
  exact ⟨(allB g h 1).2.2.2, (allB g h 2).2.2.2⟩

end PAP01
#print PAP01.degreeAt
#print PAP01.hist
#print PAP01.five
#print PAP01.cap
#print axioms PAP01.cap
#print PAP01.outsideHist
#print axioms PAP01.outsideHist
#print PAP01.totalDegree
#print axioms PAP01.totalDegree
#print PAP01.collect
#print axioms PAP01.collect
#print PAP01.equations
#print axioms PAP01.equations
#print PAP01.boundCubic
#print axioms PAP01.boundCubic
#print PAP01.oddA
#print axioms PAP01.oddA
#print PAP01.evenA
#print axioms PAP01.evenA
#print PAP01.allB
#print axioms PAP01.allB
#print PAP01.smallA
#print axioms PAP01.smallA
#print PAP01.smallB
#print axioms PAP01.smallB
