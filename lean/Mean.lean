import RandomWindow
import SeriesLaw
namespace PAP01
open MeasureTheory Filter Topology Tag
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem meanBySum (g : Mask) (j : ℤ) (t : Tag) (h : family (code (law g)) = t)
    (s : Summable (tailR t)) :
    (∫⁻ y, K g j y ∂fair) = ENNReal.ofReal (∑' k, tailR t k) := by
  rw [tailIntegral, ENNReal.ofReal_tsum_of_nonneg (tailPos _) s]
  apply tsum_congr
  intro k
  rw [wordLaw,h]
  rfl

theorem expectedK (g : Mask) (j : ℤ) :
    let t := family (code (law g))
    (t = shift → (∫⁻ y, K g j y ∂fair) = 2) ∧
    (t = startA → (∫⁻ y, K g j y ∂fair) = 6) ∧
    (t = startB → (∫⁻ y, K g j y ∂fair) = 10) ∧
    (t = affine → (∫⁻ y, K g j y ∂fair) = ∞) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simp [shiftK g h]
  · rw [meanBySum g j _ h sumA,meanA]; norm_num
  · rw [meanBySum g j _ h sumB,meanB]; norm_num
  · simp [affineK g h]

def probTail (g : Mask) (j : ℤ) (n : ℕ) :=
  (fair {y | (n:ℝ≥0∞) < K g j y}).toReal

theorem probEq (g : Mask) (j : ℤ) (n : ℕ) :
    probTail g j n = tailR (family (code (law g))) n := by
  rw [probTail,exactTail,wordLaw]
  exact ENNReal.toReal_ofReal (tailPos _ _)

theorem sqrtRate : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
  rw [div_eq_div_iff (by norm_num) (by positivity)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem scanRateA (g : Mask) (j : ℤ) (h : family (code (law g)) = startA) :
    Tendsto (fun n => nth n (probTail g j n)) atTop (𝓝 (1 / Real.sqrt 2)) := by
  rw [← sqrtRate]
  apply squeezeRoot (N:=fun n : ℕ => n) tendsto_id (probTail g j) (1/2) 4 _
    (by norm_num) (by norm_num) (by positivity)
  intro n
  rw [probEq,h]
  exact normalized (wordBoundsA n)

theorem scanRateB (g : Mask) (j : ℤ) (h : family (code (law g)) = startB)
    (r : ℝ) (hr : IsRoot r) :
    Tendsto (fun n => nth n (probTail g j n)) atTop (𝓝 (r/2)) := by
  apply squeezeRoot (N:=fun n : ℕ => n) tendsto_id (probTail g j) (1/4) 5 _
    (by norm_num) (by norm_num) (half_pos hr.1)
  intro n
  rw [probEq,h]
  exact normalized (wordBoundsB r hr n)

end
end PAP01
#print PAP01.meanBySum
#print axioms PAP01.meanBySum
#print PAP01.expectedK
#print axioms PAP01.expectedK
#print PAP01.probTail
#print PAP01.probEq
#print axioms PAP01.probEq
#print PAP01.sqrtRate
#print axioms PAP01.sqrtRate
#print PAP01.scanRateA
#print axioms PAP01.scanRateA
#print PAP01.scanRateB
#print axioms PAP01.scanRateB
