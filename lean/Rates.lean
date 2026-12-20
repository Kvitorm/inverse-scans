import Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
namespace PAP01
open Filter Topology Tag
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def IsRoot (r : ℝ) := 0 < r ∧ r^3 = r^2 + 2

theorem rootInterval {r : ℝ} (h : IsRoot r) : 1 < r ∧ r < 2 := by
  obtain ⟨a,b⟩ := h
  constructor
  · by_contra! x
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr x)]
  · by_contra! x
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr x)]

theorem rootUnique : ∃! r, IsRoot r := by
  have cont : Continuous (fun x : ℝ => x^3-x^2) := by fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    cont.continuousOn (show (2:ℝ) ∈ Set.Icc ((1:ℝ)^3-1^2) (2^3-2^2) by norm_num)
  change r^3-r^2=2 at e
  have h : IsRoot r := ⟨by linarith [hr.1], by linarith⟩
  refine ⟨r,h,?_⟩
  intro s hs
  have pos : 0 < s^2+s*r+r^2-s-r := by
    nlinarith [(rootInterval h).1, (rootInterval hs).1, mul_pos hs.1 h.1]
  have eq : (s-r)*(s^2+s*r+r^2-s-r) = 0 := by
    linear_combination hs.2 - h.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right pos.ne')

def nth (n : ℕ) (x : ℝ) := x ^ (n:ℝ)⁻¹

theorem rootModel (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun n : ℕ => nth n (c*r^n)) atTop (𝓝 r) := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have t : Tendsto (fun n : ℕ => c ^ (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=c)).rpow z (.inl hc.ne')
  apply (show Tendsto (fun n : ℕ => c ^ (n:ℝ)⁻¹ * r) atTop (𝓝 r) by
    simpa using t.mul_const r).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [nth,Real.mul_rpow hc.le (pow_nonneg hr.le _),Real.pow_rpow_inv_natCast hr.le hn.ne']

theorem squeezeRoot {α : Type} {l : Filter α} {N : α → ℕ} (ht : Tendsto N l atTop)
    (v : α → ℝ) (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : ∀ i, a*r^(N i) ≤ v i ∧ v i ≤ b*r^(N i)) :
    Tendsto (fun i => nth (N i) (v i)) l (𝓝 r) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ((rootModel a r ha hr).comp ht)
    ((rootModel b r hb hr).comp ht)
  · intro i
    exact Real.rpow_le_rpow (by positivity) (h i).1 (by positivity)
  · intro i
    exact Real.rpow_le_rpow (le_trans (by positivity) (h i).1) (h i).2 (by positivity)

theorem cubicCompare (r : ℝ) (h : IsRoot r) (v : ℕ → ℝ)
    (rec : ∀ n, v (n+3) = v (n+2) + 2*v n)
    (a b : ℝ) (base : ∀ n, n ≤ 2 → a*r^n ≤ v n ∧ v n ≤ b*r^n)
    (n : ℕ) : a*r^n ≤ v n ∧ v n ≤ b*r^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · exact base n small
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    have t := ih k (by omega)
    have u := ih (k+2) (by omega)
    rw [rec, pow_add, h.2]
    rw [pow_add] at u
    constructor <;> linarith

end
end PAP01
#print PAP01.IsRoot
#print PAP01.rootInterval
#print axioms PAP01.rootInterval
#print PAP01.rootUnique
#print axioms PAP01.rootUnique
#print PAP01.nth
#print PAP01.rootModel
#print axioms PAP01.rootModel
#print PAP01.squeezeRoot
#print axioms PAP01.squeezeRoot
#print PAP01.cubicCompare
#print axioms PAP01.cubicCompare
