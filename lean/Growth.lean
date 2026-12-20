import Mean
import Loss
namespace PAP01
open Filter Topology Tag
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem pairEven (g : Mask) (h : FamA g) (n : ℕ) [NeZero n] (hn : 2 ∣ n) :
    1*(Real.sqrt 2 / 2)^n ≤ collisions g n ∧ collisions g n ≤ 4*(Real.sqrt 2 / 2)^n := by
  have e : (Real.sqrt 2)^n = 2^(n/2) := by
    calc
      _ = (Real.sqrt 2)^(2*(n/2)) := by rw [Nat.mul_div_cancel' hn]
      _ = _ := by rw [pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply normalized
  rw [(momentsA g h n).1, if_pos hn, e]
  push_cast
  have lo : (1:ℝ) ≤ 2^(n/2) := one_le_pow₀ (by norm_num)
  constructor <;> linarith

theorem pairCubic (g : Mask) (h : FamB g) (r : ℝ) (hr : IsRoot r) (n : ℕ) [NeZero n] :
    (1/4:ℝ)*(r/2)^n ≤ collisions g n ∧ collisions g n ≤ 4*(r/2)^n := by
  have hi := rootInterval hr
  have cmp := cubicCompare r hr (fun k => (cubicSum k : ℝ))
    (by intro k; dsimp only; rw [cubicRec]; push_cast; ring) (1/4) 3
    (by
      intro k hk
      interval_cases k <;> norm_num [cubicSum] <;>
        constructor <;> nlinarith [hi.1,hi.2,le_abs_self r]) n
  apply normalized
  rw [(momentsB g h n).1]
  push_cast
  have lo : 1 ≤ r^n := one_le_pow₀ hi.1.le
  constructor <;> linarith

theorem threeRates (g : Mask) (h : FamA g ∨ FamB g) (N : ℕ → ℕ)
    [pos : ∀ i, NeZero (N i)] (ht : Tendsto N atTop atTop)
    (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (bounds : ∀ i, a*r^(N i) ≤ collisions g (N i) ∧ collisions g (N i) ≤ 4*r^(N i)) :
    Tendsto (fun i => nth (N i) (collisions g (N i))) atTop (𝓝 r) ∧
    Tendsto (fun i => nth (N i) (missing g (N i))) atTop (𝓝 r) ∧
    Tendsto (fun i => nth (N i) (uniformLoss g (N i))) atTop (𝓝 r) := by
  refine ⟨squeezeRoot ht _ a 4 r ha (by norm_num) hr bounds,?_,?_⟩
  · apply squeezeRoot ht _ (a/3) 4 r (by positivity) (by norm_num) hr
    intro i
    have e := compareLoss g h (N i)
    have b := bounds i
    constructor <;> linarith
  · apply squeezeRoot ht _ (a/3) 4 r (by positivity) (by norm_num) hr
    intro i
    have e := compareLoss g h (N i)
    have b := bounds i
    constructor <;> linarith

theorem ratesA (g : Mask) (h : FamA g) (j : ℤ) :
    let N := fun i : ℕ => i+i+2
    let r := 1 / Real.sqrt 2
    Tendsto (fun i => nth (N i) (collisions g (N i))) atTop (𝓝 r) ∧
    Tendsto (fun i => nth (N i) (missing g (N i))) atTop (𝓝 r) ∧
    Tendsto (fun i => nth (N i) (uniformLoss g (N i))) atTop (𝓝 r) ∧
    Tendsto (fun i => nth i (probTail g j i)) atTop (𝓝 r) := by
  have ht : Tendsto (fun i : ℕ => i+i+2) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ i+i+2 by omega) tendsto_id
  have fam : family (code (law g)) = startA := by
    simp only [FamA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨x,y,z⟩ := threeRates g (.inl h) (fun i => i+i+2) ht 1 (1/Real.sqrt 2)
    (by norm_num) (by positivity) (fun i => by
      rw [← sqrtRate]
      exact pairEven g h (i+i+2) (by omega))
  exact ⟨x,y,z,scanRateA g j fam⟩

theorem ratesB (g : Mask) (h : FamB g) (j : ℤ) (r : ℝ) (hr : IsRoot r) :
    Tendsto (fun i : ℕ => nth (i+1) (collisions g (i+1))) atTop (𝓝 (r/2)) ∧
    Tendsto (fun i : ℕ => nth (i+1) (missing g (i+1))) atTop (𝓝 (r/2)) ∧
    Tendsto (fun i : ℕ => nth (i+1) (uniformLoss g (i+1))) atTop (𝓝 (r/2)) ∧
    Tendsto (fun i => nth i (probTail g j i)) atTop (𝓝 (r/2)) := by
  have ht : Tendsto (fun i : ℕ => i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ i+1 by omega) tendsto_id
  have fam : family (code (law g)) = startB := by
    simp only [FamB, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h <;> rw [h] <;> rfl
  obtain ⟨x,y,z⟩ := threeRates g (.inr h) (fun i => i+1) ht (1/4) (r/2)
    (by norm_num) (half_pos hr.1) (fun i => pairCubic g h r hr (i+1))
  exact ⟨x,y,z,scanRateB g j fam r hr⟩

end
end PAP01
#print PAP01.pairEven
#print axioms PAP01.pairEven
#print PAP01.pairCubic
#print axioms PAP01.pairCubic
#print PAP01.threeRates
#print axioms PAP01.threeRates
#print PAP01.ratesA
#print axioms PAP01.ratesA
#print PAP01.ratesB
#print axioms PAP01.ratesB
