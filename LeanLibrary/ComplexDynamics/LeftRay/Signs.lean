module

public import LeanLibrary.ComplexDynamics.LeftRay.Series

/-! LeftRay — Signs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LeftRay

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

theorem right_nonreal (hc : c.im ≠ 0) (ht : potential c 0 < σ) :
    0 ≤ (upperRay c 1 σ).re ∧ c.im*(upperRay c 1 σ).im ≤ 0 := by
  let s := Real.exp (-σ) / Real.exp (-potential c 0)
  have he : rayInput c 1 σ = (s:ℂ) := by
    rw [rayInput,radiusPoint,one_mul,basinRadius,← ofReal_div]
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (Real.exp_pos _) (Real.exp_pos _),
     (div_lt_one (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (neg_lt_neg ht))⟩
  have hp := mul_pos (basin_range c).1 hs.1
  obtain ⟨h₁,h₂⟩ := numerator hc hs
  rw [upperRay,highPoint,he,← ofReal_mul,div_eq_mul_inv,← ofReal_inv,re_mul_ofReal,im_mul_ofReal,
    ← mul_assoc c.im]
  exact ⟨mul_nonneg h₁ (inv_pos.mpr hp).le,mul_nonpos_of_nonpos_of_nonneg h₂ (inv_pos.mpr hp).le⟩

theorem right (ht : potential c 0 < σ) :
    0 ≤ (upperRay c 1 σ).re ∧ c.im*(upperRay c 1 σ).im ≤ 0 := by
  by_cases hc : c.im = 0
  · have hh : Tendsto (fun x : ℝ => c+x*I) (𝓝[>] 0) (𝓝 c) := by
      have hh : Continuous (fun x : ℝ => c+x*I) := by fun_prop
      simpa using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have hu := (UpperRayContinuity.joint_upper norm_one (c,σ) ht).tendsto.comp
      (hh.prodMk_nhds (tendsto_const_nhds (x := σ)))
    have hv := (continuous_green_pair.continuousAt.tendsto.comp
      (hh.prodMk_nhds (tendsto_const_nhds (x := (0:ℂ))))).eventually (gt_mem_nhds ht)
    refine ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hu) ?_,by simp [hc]⟩
    filter_upwards [hv,self_mem_nhdsWithin] with x hx hx'
    have h : (c+x*I).im ≠ 0 := by simpa [hc] using (show 0 < x from hx').ne'
    exact (right_nonreal h hx).1
  exact right_nonreal hc ht

theorem left (ht : potential c 0 < σ) :
    (upperRay c (-1) σ).re ≤ 0 ∧ 0 ≤ c.im*(upperRay c (-1) σ).im := by
  have he : upperRay c (-1) σ = -upperRay c 1 σ := by
    rw [upperRay,upperRay,show rayInput c (-1) σ = -rayInput c 1 σ by
      simp [rayInput,radiusPoint,neg_div],negative_high (basin_series c) (upper_input norm_one ht)]
  rw [he,neg_re,neg_im,mul_neg]
  exact ⟨neg_nonpos.mpr (right ht).1,neg_nonneg.mpr (right ht).2⟩

end LeanLibrary.LeftRay
