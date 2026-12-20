import Scan
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
namespace PAP01
open MeasureTheory Filter Topology Tag
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev Tape := ℤ → Bool
def coin : Measure Bool := (2:ℝ≥0∞)⁻¹ • Measure.count
instance coinProb : IsProbabilityMeasure coin where
  measure_univ := by
    rw [coin, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.finite_univ)]
    simp
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
theorem coinMass (b : Bool) : coin {b} = (2:ℝ≥0∞)⁻¹ := by
  simp [coin]
def fair : Measure Tape := Measure.infinitePi (fun _ : ℤ => coin)
instance fairProb : IsProbabilityMeasure fair := by unfold fair; infer_instance

def loc (j : ℤ) (k : ℕ) : Fin k ↪ ℤ :=
  ⟨fun i => j + k - i.val, by intro i l h; dsimp at h; apply Fin.ext; omega⟩
def window (j : ℤ) (k : ℕ) (y : Tape) (i : Fin k) := y (loc j k i)

theorem windowMeas (j : ℤ) (k : ℕ) : Measurable (window j k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (loc j k i)

theorem windowMass (j : ℤ) (k : ℕ) (w : Fin k → Bool) :
    fair (window j k ⁻¹' {w}) = ((2:ℝ≥0∞)^k)⁻¹ := by
  let f := loc j k
  let t := Function.extend f w (fun _ => false)
  have eq : window j k ⁻¹' {w} =
      (↑(Finset.univ.map f) : Set ℤ).pi (fun i => {t i}) := by
    ext y
    change (window j k y = w) ↔ ∀ i ∈ Finset.univ.map f, y i = t i
    constructor
    · intro e i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
      exact (congrFun e a).trans (f.injective.extend_apply w (fun _ => false) a).symm
    · intro e
      funext i
      exact (e (f i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).trans
        (f.injective.extend_apply w (fun _ => false) i)
  rw [eq, fair, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [coinMass, ENNReal.inv_pow]

def unresolved (g : Mask) (j : ℤ) (k : ℕ) : Set Tape :=
  {y | ∃ a b, follow g k a (window j k y) ≠ follow g k b (window j k y)}

theorem measurableU (g : Mask) (j : ℤ) (k : ℕ) : MeasurableSet (unresolved g j k) :=
  (windowMeas j k) (Set.Finite.measurableSet
    (Set.toFinite {w : Fin k → Bool | ∃ a b, follow g k a w ≠ follow g k b w}))

theorem nested (g : Mask) (j : ℤ) : Antitone (unresolved g j) := by
  apply antitone_nat_of_succ_le
  rintro k y ⟨a,b,h⟩
  have e : Fin.tail (window j (k+1) y) = window j k y := by
    funext i
    change y (j + ((k+1:ℕ):ℤ) - (i.succ.val:ℤ)) = y (j + k - i.val)
    congr 1
    simp only [Fin.val_succ]
    omega
  rw [follow, follow, e] at h
  exact ⟨_,_,h⟩

def K (g : Mask) (j : ℤ) (y : Tape) : ℝ≥0∞ :=
  ∑' k, (unresolved g j k).indicator (1 : Tape → ℝ≥0∞) y

theorem neverSync (g : Mask) (j : ℤ) (y : Tape) (h : ∀ k, y ∈ unresolved g j k) :
    K g j y = ∞ := by
  simp only [K, Set.indicator_of_mem (h _), Pi.one_apply]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem firstSync (g : Mask) (j : ℤ) (y : Tape) (m : ℕ)
    (h : ∀ k, y ∈ unresolved g j k ↔ k < m) : K g j y = m := by
  unfold K
  rw [tsum_eq_sum (s:=Finset.range m) (fun b hb =>
    Set.indicator_of_notMem (mt (h b).mp (mt Finset.mem_range.mpr hb)) _)]
  rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun b hb =>
    Set.indicator_of_mem ((h b).mpr (Finset.mem_range.mp hb)) _)]
  simp

theorem scanTail (g : Mask) (j : ℤ) (k : ℕ) : {y | (k:ℝ≥0∞) < K g j y} = unresolved g j k := by
  classical
  ext y
  change (k:ℝ≥0∞) < K g j y ↔ _
  by_cases h : ∃ m, y ∉ unresolved g j m
  · have e (i : ℕ) : y ∈ unresolved g j i ↔ i < Nat.find h := by
      constructor
      · intro hi
        exact lt_of_not_ge fun he => Nat.find_spec h (nested g j he hi)
      · intro hi
        exact not_not.mp (Nat.find_min h hi)
    rw [firstSync g j y _ e,e]
    exact Nat.cast_lt
  · push Not at h
    rw [neverSync g j y h]
    exact iff_of_true (ENNReal.natCast_lt_top _) (h k)

theorem unresolvedMass (g : Mask) (j : ℤ) (k : ℕ) :
    fair (unresolved g j k) = ENNReal.ofReal ((count g allPairs k : ℝ) / 2^k) := by
  let s := Finset.univ.filter (fun w : Fin k → Bool =>
    ∃ a b, follow g k a w ≠ follow g k b w)
  have eq : unresolved g j k = ⋃ w ∈ s, window j k ⁻¹' {w} := by
    ext y
    simp [unresolved,s]
  rw [eq, measure_biUnion_finset (Set.pairwiseDisjoint_fiber _ _)
    (fun w _ => (windowMeas j k) (measurableSet_singleton _)),cardinal]
  simp only [windowMass,Finset.sum_const,nsmul_eq_mul, Int.cast_natCast,
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [div_eq_mul_inv]

theorem exactTail (g : Mask) (j : ℤ) (k : ℕ) :
    fair {y | (k:ℝ≥0∞) < K g j y} = ENNReal.ofReal ((count g allPairs k : ℝ) / 2^k) := by
  rw [scanTail,unresolvedMass]

theorem measK (g : Mask) (j : ℤ) : Measurable (K g j) := by
  apply Measurable.ennreal_tsum
  intro k
  exact measurable_const.indicator (measurableU g j k)

theorem tailIntegral (g : Mask) (j : ℤ) :
    (∫⁻ y, K g j y ∂fair) = ∑' k, ENNReal.ofReal ((count g allPairs k : ℝ) / 2^k) := by
  unfold K
  rw [lintegral_tsum (f:=fun k => (unresolved g j k).indicator (1 : Tape → ℝ≥0∞)) (fun k => (measurable_const.indicator (measurableU g j k)).aemeasurable)]
  exact tsum_congr (fun k => (lintegral_indicator_one (measurableU g j k)).trans
    (unresolvedMass g j k))

theorem shiftK (g : Mask) (h : family (code (law g)) = shift) (j : ℤ) (y : Tape) :
    K g j y = 2 := by
  have zero := shiftTail g h 0
  rw [cardinal] at zero
  have e := Finset.card_eq_zero.mp (Int.ofNat_eq_zero.mp zero)
  have no : y ∉ unresolved g j 2 := by
    intro hy
    exact Finset.notMem_empty (window j 2 y) (e ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  have one : y ∈ unresolved g j 1 := by
    exact ⟨(true,true),(false,false),fun he => Bool.noConfusion (congrArg Prod.snd he)⟩
  suffices K g j y = ↑(2:ℕ) by simpa using this
  apply firstSync
  intro k
  exact ⟨fun hk => lt_of_not_ge (fun ge => no (nested g j ge hk)),
    fun hk => nested g j (show k ≤ 1 by omega) one⟩

theorem affineK (g : Mask) (h : family (code (law g)) = affine) (j : ℤ) (y : Tape) :
    K g j y = ∞ := by
  apply neverSync
  intro k
  have e := affineCount g h k
  rw [cardinal] at e
  have fullSet : (Finset.univ.filter (fun w : Fin k → Bool =>
      ∃ a b, follow g k a w ≠ follow g k b w)).card = (Finset.univ : Finset (Fin k → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact_mod_cast e
  exact Finset.card_filter_eq_iff.mp fullSet (window j k y) (Finset.mem_univ _)

end
end PAP01
#print PAP01.Tape
#print PAP01.coin
#print PAP01.coinMass
#print axioms PAP01.coinMass
#print PAP01.fair
#print PAP01.loc
#print PAP01.window
#print PAP01.windowMeas
#print axioms PAP01.windowMeas
#print PAP01.windowMass
#print axioms PAP01.windowMass
#print PAP01.unresolved
#print PAP01.measurableU
#print axioms PAP01.measurableU
#print PAP01.nested
#print axioms PAP01.nested
#print PAP01.K
#print PAP01.neverSync
#print axioms PAP01.neverSync
#print PAP01.firstSync
#print axioms PAP01.firstSync
#print PAP01.scanTail
#print axioms PAP01.scanTail
#print PAP01.unresolvedMass
#print axioms PAP01.unresolvedMass
#print PAP01.exactTail
#print axioms PAP01.exactTail
#print PAP01.measK
#print axioms PAP01.measK
#print PAP01.tailIntegral
#print axioms PAP01.tailIntegral
#print PAP01.shiftK
#print axioms PAP01.shiftK
#print PAP01.affineK
#print axioms PAP01.affineK
