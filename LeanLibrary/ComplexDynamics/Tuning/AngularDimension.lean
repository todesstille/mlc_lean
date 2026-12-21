module
public import Mathlib.Topology.MetricSpace.HausdorffDimension

public import LeanLibrary.ComplexDynamics.Tuning.TowerTrace

/-! Hausdorff dimension of the allowed directions for a marked return and an infinite tower. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.PeriodicDirections

variable {d w u : ℂ} {m n i : ℕ} {α β : ℝ}

def angleSet (α β : ℝ) (m : ℕ) :=
  {s ∈ Icc α β | direction s ∈ angularCantor α β m}

def wordSet (α β : ℝ) (m : ℕ) (n : ℕ) (a : Fin n → Bool) :=
  {s ∈ angleSet α β m | digits α β m n (direction s) = a}

theorem word_diameter (h : WakeData α β m w) (a : Fin n → Bool) :
    ediam (wordSet α β m n a) ≤ ENNReal.ofReal ((((2:ℝ)^(m+1))^n)⁻¹) := by
  apply ediam_le
  rintro s ⟨⟨hs,hu⟩,ha⟩ t ⟨⟨ht,hv⟩,hb⟩
  rw [edist_dist, ← one_div]
  apply ENNReal.ofReal_le_ofReal
  refine (same_cylinder h hu hv hs ht rfl rfl (ha.trans hb.symm)).trans ?_
  exact div_le_div_of_nonneg_right (by linarith [(root_portrait h).2.choose_spec.upper]) (by positivity)

theorem angular_measure (h : WakeData α β m w) :
    Measure.hausdorffMeasure ((↑(m+1) : ℝ)⁻¹) (angleSet α β m) ≤ 1 := by
  let r (n : ℕ) := ENNReal.ofReal ((((2:ℝ)^(m+1))^n)⁻¹)
  have hr : Tendsto r atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < 2^(m+1) by linarith [scale_gt_two h])
    simpa [r] using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp ht)
  have ht : ∀ᶠ n in atTop, ∀ i, ediam (wordSet α β m n i) ≤ r n :=
    Eventually.of_forall fun _ i => word_diameter h i
  have hc : ∀ᶠ n in atTop, angleSet α β m ⊆ ⋃ i, wordSet α β m n i :=
    Eventually.of_forall fun _ _ hs => mem_iUnion.mpr ⟨_,hs,rfl⟩
  refine (Measure.hausdorffMeasure_le_liminf_sum _ _ r hr (wordSet α β m) ht hc).trans ?_
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  refine hn.trans ((Finset.sum_le_sum fun i _ =>
    ENNReal.rpow_le_rpow (word_diameter h i) (by positivity : 0 ≤ (↑(m+1):ℝ)⁻¹)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_rpow,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ← pow_mul, Nat.mul_comm (m+1) n,pow_mul, ENNReal.pow_rpow_inv_natCast (Nat.succ_ne_zero m)]
  norm_num

theorem angular_dimension (h : WakeData α β m w) :
    dimH (angularCantor α β m) ≤ ENNReal.ofReal ((↑(m+1) : ℝ)⁻¹) := by
  have hs : angularCantor α β m ⊆ direction '' angleSet α β m := by
    intro u hu
    obtain ⟨s,hs,he⟩ := orbit_in_arc h hu 0
    change u = direction s at he
    exact ⟨s,⟨hs,he ▸ hu⟩,he.symm⟩
  have hf : Differentiable ℝ direction := by unfold LeanLibrary.DynamicalRays.direction; fun_prop
  let d : ℝ≥0 := ⟨(↑(m+1):ℝ)⁻¹,by positivity⟩
  refine (dimH_mono hs).trans ((hf.differentiableOn.dimH_image_le).trans ?_)
  rw [show ENNReal.ofReal ((↑(m+1) : ℝ)⁻¹) = ↑d from (ENNReal.coe_nnreal_eq d).symm]
  exact dimH_le_of_hausdorffMeasure_ne_top ((angular_measure h).trans_lt ENNReal.one_lt_top).ne

/-- This conclusion concerns external directions, not the size of their
parameter impressions. -/
theorem tower_dimension {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
    (h : SatelliteChain p B θ roots) (S : ∀ i, LevelSector p B θ roots i) :
    dimH (⋂ i, levelAngles S i) = 0 := by
  have hp := (all_strict h (all_positive h)).tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun i => ENNReal.ofReal (↑(p (i+1)) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hp))
  apply le_zero_iff.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hr
  refine Eventually.of_forall fun i => (dimH_mono (iInter_subset (levelAngles S) i)).trans ?_
  dsimp only
  rw [(S i).length]
  exact angular_dimension (S i).data.wake

end LeanLibrary.Tuning
