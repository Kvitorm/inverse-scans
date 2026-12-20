import Rates
namespace PAP01
open Filter Topology Tag
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem initAux (t : Tag) : initial t = (match t with | .dead => 0 | _ => 1) := by
  cases t <;> rfl

def coeffR (t : Tag) (n : ℕ) : ℝ := continuations n t
def tailR (t : Tag) (n : ℕ) := coeffR t n / 2^n

theorem coeffPos (t : Tag) (n : ℕ) : 0 ≤ coeffR t n := by
  have aux (m : ℕ) (u : Tag) : 0 ≤ continuations m u := by
    induction m generalizing u with
    | zero => simp [continuations,initial]; split <;> decide
    | succ m ih => rw [continuations]; exact add_nonneg (ih _) (ih _)
  exact Int.cast_nonneg.mpr (aux n t)

theorem recA (n : ℕ) : coeffR startA (n+2) = 2*coeffR startA n + 2 := by
  have hd (k : ℕ) : continuations k dead = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [continuations,edges,ih]
  induction n with
  | zero => norm_num [coeffR,continuations,initAux,edges]
  | succ n ih =>
    simp only [coeffR,continuations,edges,hd, Int.cast_add,Int.cast_zero] at ih ⊢
    linarith

theorem recB (n : ℕ) : coeffR startB (n+3) = coeffR startB (n+2)+2*coeffR startB n+2 := by
  have hd (k : ℕ) : continuations k dead = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [continuations,edges,ih]
  induction n with
  | zero => norm_num [coeffR,continuations,initAux,edges]
  | succ n ih =>
    simp only [coeffR,continuations,edges,hd,Int.cast_add,Int.cast_zero] at ih ⊢
    linarith

theorem sqrtRange : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem wordBoundsA (n : ℕ) :
    (1/2:ℝ)*(Real.sqrt 2)^n ≤ coeffR startA n ∧ coeffR startA n ≤ 4*(Real.sqrt 2)^n := by
  have d : (Real.sqrt 2)^n ≤ coeffR startA n ∧ coeffR startA n+2 ≤ 4*(Real.sqrt 2)^n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => norm_num [coeffR,continuations,initAux,edges]
      | 1 =>
        norm_num [coeffR,continuations,initAux,edges]
        linarith [sqrtRange.2]
      | k+2 =>
        rw [recA, pow_add,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        have t := ih k (by omega)
        constructor <;> linarith
  constructor <;> linarith [show 0 ≤ (Real.sqrt 2)^n by positivity]

theorem wordBoundsB (r : ℝ) (h : IsRoot r) (n : ℕ) :
    (1/4:ℝ)*r^n ≤ coeffR startB n ∧ coeffR startB n ≤ 5*r^n := by
  have hi := rootInterval h
  have base (m : ℕ) (hm : m ≤ 2) :
      1*r^m ≤ coeffR startB m+1 ∧ coeffR startB m+1 ≤ 5*r^m := by
    interval_cases m <;> norm_num [coeffR,continuations,initAux,edges] <;>
      constructor <;> nlinarith [hi.1,hi.2,le_abs_self r]
  have t := cubicCompare r h (fun m => coeffR startB m+1)
    (by intro m; dsimp only; rw [recB]; ring) 1 5 base n
  have lo : 1 ≤ coeffR startB n := by
    clear t
    induction n with
    | zero => norm_num [coeffR,continuations,initAux,edges]
    | succ n ih =>
      have s : coeffR startB n + coeffR hb n = coeffR startB (n+1) := by
        simp [coeffR,continuations,edges]
      linarith [coeffPos hb n]
  constructor <;> linarith

theorem normalized {x a b r : ℝ} {n : ℕ} (e : a*r^n ≤ x ∧ x ≤ b*r^n) :
    a*(r/2)^n ≤ x/2^n ∧ x/2^n ≤ b*(r/2)^n := by
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right e.1 (by positivity),div_le_div_of_nonneg_right e.2 (by positivity)⟩

theorem tailPos (t : Tag) (n : ℕ) : 0 ≤ tailR t n :=
  div_nonneg (coeffPos t n) (by positivity)

theorem sumBound (t : Tag) (r c : ℝ) (hr : 0 < r) (hu : r < 2)
    (h : ∀ n, coeffR t n ≤ c*r^n) : Summable (tailR t) := by
  have s := summable_geometric_of_lt_one (show 0 ≤ r/2 by positivity)
    (show r/2 < 1 by linarith)
  apply Summable.of_nonneg_of_le (tailPos t) _ (s.mul_left c)
  intro n
  rw [tailR,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem sumA : Summable (tailR startA) :=
  sumBound _ (Real.sqrt 2) 4 (by positivity) sqrtRange.2 (fun n => (wordBoundsA n).2)

theorem sumB : Summable (tailR startB) := by
  obtain ⟨r,h,_⟩ := rootUnique
  exact sumBound _ r 5 h.1 (rootInterval h).2 (fun n => (wordBoundsB r h n).2)

theorem geoHalf : HasSum (fun n : ℕ => ((1:ℝ)/2)^n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) using 1
  norm_num

theorem meanA : ∑' n, tailR startA n = 6 := by
  let t := tailR startA
  have e (n : ℕ) : t (n+2) = (1/2)*t n + (1/2)*((1:ℝ)/2)^n := by
    simp only [t,tailR,recA,pow_add,div_pow,one_pow]
    field_simp
  have s : Summable t := sumA
  have eq := s.sum_add_tsum_nat_add 2
  simp only [e] at eq
  rw [Summable.tsum_add (s.mul_left _) (geoHalf.summable.mul_left _),
    tsum_mul_left,tsum_mul_left,geoHalf.tsum_eq] at eq
  have first : ∑ n ∈ Finset.range 2, t n = 2 := by
    norm_num [Finset.sum_range_succ, t,tailR,coeffR,continuations,initAux,edges]
  rw [first] at eq
  change ∑' n, t n = 6
  linarith

theorem meanB : ∑' n, tailR startB n = 10 := by
  let t := tailR startB
  have e (n : ℕ) : t (n+3) = ((1/2)*t (n+2) + (1/4)*t n) + (1/4)*((1:ℝ)/2)^n := by
    simp only [t,tailR,recB,pow_add,div_pow,one_pow]
    field_simp
    ring
  have s : Summable t := sumB
  have s2 := (summable_nat_add_iff 2).mpr s
  have eq := s.sum_add_tsum_nat_add 3
  have eq2 := s.sum_add_tsum_nat_add 2
  simp only [e] at eq
  rw [Summable.tsum_add ((s2.mul_left _).add (s.mul_left _)) (geoHalf.summable.mul_left _),
    Summable.tsum_add (s2.mul_left _) (s.mul_left _),
    tsum_mul_left,tsum_mul_left,tsum_mul_left,geoHalf.tsum_eq] at eq
  have first : ∑ n ∈ Finset.range 2, t n = 2 := by
    norm_num [Finset.sum_range_succ, t,tailR,coeffR,continuations,initAux,edges]
  have third : ∑ n ∈ Finset.range 3, t n = 3 := by
    norm_num [Finset.sum_range_succ, t,tailR,coeffR,continuations,initAux,edges]
  rw [third] at eq
  rw [first] at eq2
  change ∑' n, t n = 10
  linarith

end
end PAP01
#print PAP01.initAux
#print axioms PAP01.initAux
#print PAP01.coeffR
#print PAP01.tailR
#print PAP01.coeffPos
#print axioms PAP01.coeffPos
#print PAP01.recA
#print axioms PAP01.recA
#print PAP01.recB
#print axioms PAP01.recB
#print PAP01.sqrtRange
#print axioms PAP01.sqrtRange
#print PAP01.wordBoundsA
#print axioms PAP01.wordBoundsA
#print PAP01.wordBoundsB
#print axioms PAP01.wordBoundsB
#print PAP01.normalized
#print axioms PAP01.normalized
#print PAP01.tailPos
#print axioms PAP01.tailPos
#print PAP01.sumBound
#print axioms PAP01.sumBound
#print PAP01.sumA
#print axioms PAP01.sumA
#print PAP01.sumB
#print axioms PAP01.sumB
#print PAP01.geoHalf
#print axioms PAP01.geoHalf
#print PAP01.meanA
#print axioms PAP01.meanA
#print PAP01.meanB
#print axioms PAP01.meanB
