import Rates
namespace PAP01
open Filter Topology Tag
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem lossByOutput (g : Mask) (n : ℕ) [NeZero n] :
    uniformLoss g n = (∑ y : RingWord n, (degreeAt g y:ℝ)*Real.logb 2 (degreeAt g y)) / 2^n := by
  have e (x : RingWord n) : (1 / (2:ℝ)^n) /
      (degreeAt g (globalMap g x) / (2:ℝ)^n) = (degreeAt g (globalMap g x):ℝ)⁻¹ := by
    rw [div_div_div_cancel_right₀ (by positivity : (2:ℝ)^n ≠ 0), one_div]
  simp only [uniformLoss,e,Real.logb_inv,neg_neg]
  rw [← Finset.mul_sum,one_div,inv_mul_eq_div]
  congr 1
  rw [← Fintype.sum_fiberwise (globalMap (n:=n) g)]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ _ : Fiber g y, Real.logb 2 (degreeAt g y) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      rw [x.property]
    _ = _ := by simp [degreeAt]

theorem collectReal (g : Mask) (h : FamA g ∨ FamB g) (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    (∑ y : RingWord n, f (degreeAt g y)) =
      f 0*hist g n 0 + f 1*hist g n 1 + f 2*hist g n 2 + f 3*hist g n 3 := by
  have eq (j : ℕ) : (hist g n j : ℝ) =
      ∑ y : RingWord n, if degreeAt g y = j then (1:ℝ) else 0 := by
    simp only [hist,Finset.sum_boole]
  simp only [eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have le := cap g h y
  generalize degreeAt g y = d at *
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> simp

theorem lossFormula (g : Mask) (h : FamA g ∨ FamB g) (n : ℕ) [NeZero n] :
    uniformLoss g n = (2*(hist g n 2:ℝ) + 3*Real.logb 2 3*hist g n 3) / 2^n := by
  rw [lossByOutput,collectReal g h n (fun d => d * Real.logb 2 d)]
  norm_num [Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)]

theorem logBounds : 1 ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 2 := by
  have h : (1:ℝ) < 2 := by norm_num
  have u := Real.logb_le_logb_of_le h (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ 3 by norm_num)
  have v := Real.logb_le_logb_of_le h (show (0:ℝ) < 3 by norm_num) (show (3:ℝ) ≤ 2^(2:ℕ) by norm_num)
  rw [Real.logb_pow,Real.logb_self_eq_one h] at v
  rw [Real.logb_self_eq_one h] at u
  exact ⟨u,by norm_num at v; exact v⟩

def collisions (g : Mask) (n : ℕ) [NeZero n] := (moment g n 2:ℝ) / 2^n
def missing (g : Mask) (n : ℕ) [NeZero n] := (hist g n 0:ℝ) / 2^n

theorem compareLoss (g : Mask) (h : FamA g ∨ FamB g) (n : ℕ) [NeZero n] :
    collisions g n / 3 ≤ missing g n ∧ missing g n ≤ collisions g n ∧
    collisions g n / 3 ≤ uniformLoss g n ∧ uniformLoss g n ≤ collisions g n := by
  obtain ⟨z,_,p,_,_⟩ := equations g h n
  rw [collisions,missing,lossFormula g h,z,p]
  push_cast
  have a := mul_le_mul_of_nonneg_right logBounds.1 (Nat.cast_nonneg (α:=ℝ) (hist g n 3))
  have b := mul_le_mul_of_nonneg_right logBounds.2 (Nat.cast_nonneg (α:=ℝ) (hist g n 3))
  have c := Nat.cast_nonneg (α:=ℝ) (hist g n 2)
  have d := Nat.cast_nonneg (α:=ℝ) (hist g n 3)
  field_simp
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩

theorem oddZero (g : Mask) (h : FamA g) (n : ℕ) [NeZero n] (hn : ¬ 2 ∣ n) :
    collisions g n = 0 ∧ missing g n = 0 ∧ uniformLoss g n = 0 := by
  have z : collisions g n = 0 := by simp [collisions,(momentsA g h n).1,hn]
  have e := compareLoss g (.inl h) n
  exact ⟨z, by linarith,by linarith⟩

end
end PAP01
#print PAP01.lossByOutput
#print axioms PAP01.lossByOutput
#print PAP01.collectReal
#print axioms PAP01.collectReal
#print PAP01.lossFormula
#print axioms PAP01.lossFormula
#print PAP01.logBounds
#print axioms PAP01.logBounds
#print PAP01.collisions
#print PAP01.missing
#print PAP01.compareLoss
#print axioms PAP01.compareLoss
#print PAP01.oddZero
#print axioms PAP01.oddZero
