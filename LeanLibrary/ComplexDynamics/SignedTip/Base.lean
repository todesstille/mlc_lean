module

public import LeanLibrary.ComplexDynamics.CompanionTip.Result
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Result

/-! Identify the physical half plane and the two canonical dynamical labels. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedTip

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

theorem real_slope : slope₀ = ((2*Real.pi^2:ℝ):ℂ) := by
  rw [slope₀,kappa,mul_pow,I_sq]
  push_cast;ring

/-- Pin down the imaginary contribution of the base point in
the cubic physical scaling, using the second fixed point. -/
theorem base_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (OuterBridge.plane n 0).im) atTop
      (𝓝 (2*Real.pi^2*Real.pi)) := by
  have hh := move_limit 0
  let R := ‖mirror 0‖+1
  have hv : ∀ᶠ n : ℕ in atTop, ‖move n 0‖ < R :=
    hh.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hs : Tendsto (fun n => chord n 0 (move n 0)) atTop (𝓝 slope₀) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro r hr
    filter_upwards [uniform_chord R hr,hv] with n hn hm
    rw [dist_eq_norm]
    exact hn 0 _ (by rw [norm_zero];unfold R;positivity) hm.le
  have hl := Complex.continuous_im.continuousAt.tendsto.comp
    (hs.mul (tendsto_const_nhds (x := (0:ℂ)) |>.sub hh))
  have he : (slope₀ * (0-mirror 0)).im / 2 = 2*Real.pi^2*Real.pi := by
    rw [real_slope,im_ofReal_mul]
    simp [mirror,kappa]
    ring
  rw [← he]
  apply (hl.div_const (2:ℝ)).congr'
  filter_upwards [move_identity 0,hv,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with n hn hm hN
  have hg (z : ℂ) (hz : ‖z‖ ≤ R) : (n:ℂ)-z ≠ 0 :=
    sub_ne_zero.mpr (fun h => by rw [← h,Complex.norm_natCast] at hz;linarith)
  have hc : OuterBridge.plane n (move n 0) = conj (OuterBridge.plane n 0) := hn
  change (chord n 0 (move n 0) * (0-move n 0)).im / 2 = _
  rw [← MeridianArc.factor (hg 0 (by rw [norm_zero];unfold R;positivity)) (hg _ hm.le),hc,
    show (n:ℂ)^3 = ((n:ℝ)^3:ℝ) by push_cast;rfl,im_ofReal_mul,sub_im,conj_im]
  ring

end LeanLibrary.SignedTip
