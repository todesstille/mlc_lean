module

public import LeanLibrary.ComplexDynamics.AdjacentCuts.Translate

/-! AdjacentCuts — Base. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentCuts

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

open LeanLibrary.LeftRay LeanLibrary.SignedTip

open LeanLibrary.RayWindow

open LeanLibrary.DyadicTrace
variable {Q : ℂ → ℂ}

open LeanLibrary.CriticalCoordinate LeanLibrary.RayLink

open LeanLibrary.OrbitDirection LeanLibrary.ParameterContinuity

open LeanLibrary.RealCoordinate

open LeanLibrary.SheetArgument LeanLibrary.ParameterInfinity LeanLibrary.ExternalContraction

open LeanLibrary.DyadicOrientation LeanLibrary.PrimaryArc LeanLibrary.PrimaryWake LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.PeriodicSpacing LeanLibrary.MinimumArc
open LeanLibrary.PrimaryComponent LeanLibrary.PrimaryFourRays LeanLibrary.UnitFractionOrbit LeanLibrary.GapParameters

open LeanLibrary.CompanionWake

open LeanLibrary.BottomCut LeanLibrary.TraceBarrier LeanLibrary.WakeBoundary

/-- The two vertical accesses meet an entirely escaping interval. -/
theorem whole_base :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ segment ℝ (base 1) (base 3),
      ‖z‖ ≤ 3+Real.pi ∧ z.im < 0 ∧ OuterBridge.plane n z ∉ mandelbrotSet := by
  obtain ⟨δ,hδ,ha⟩ := MirrorLine.strip_avoids (3+Real.pi)
  filter_upwards [ha] with n hn
  intro z hz
  have hh (t : ℝ) (ht : |t| ≤ 3) : base t ∈ closedBall (0:ℂ) (3+Real.pi) := by
    apply mem_closedBall_zero_iff.mpr
    refine (norm_sub_le _ _).trans ?_
    simpa [abs_of_pos Real.pi_pos] using ht
  have hb := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0:ℂ) (3+Real.pi)).segment_subset
      (hh 1 (by norm_num)) (hh 3 (by norm_num)) hz)
  have he : z.im = -Real.pi := by
    obtain ⟨a,b,_,_,he,rfl⟩ := hz
    rw [add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul,
      show (base 1).im = -Real.pi by simp [base],
      show (base 3).im = -Real.pi by simp [base],← add_mul,he,one_mul]
  exact ⟨hb,by linarith [Real.pi_pos],hn _ ((abs_re_le_norm _).trans hb) (by simpa [he] using hδ.le)⟩

/-- Each primary landing excludes every distinct closed primary limb. -/
theorem Hit.away {m : ℕ} (h : Hit m n x) (hw : WakeData ε ρ p c)
    (hc : c ∈ closure mainCardioid) (he : c ≠ cardioidParam (primaryMultiplier (n+2))) :
    OuterBridge.plane m x ∉ closure (openWake ε ρ c) := by
  have hd := CompanionWake.data (by omega : 1 < (n+1)+1)
  have hn := (primitive_primary (by omega : 1 < n+2)).norm'_eq_one (by omega)
  have hh := NestedWakes.wakes_separate hw hd he
    (wake_misses_cardioid hw (cardioid_boundary hn cardioid_image))
    (wake_misses_cardioid hd hc)
  exact fun h' => Set.disjoint_left.mp hh h' (subset_closure h.side)

theorem Hit.distinct {m j : ℕ} (h : Hit m n x) (g : Hit m j y) (hne : n ≠ j) : x ≠ y := by
  have hb := primitive_primary (by omega : 1 < j+2)
  have hn := hb.norm'_eq_one (by omega)
  have hd : cardioidParam (primaryMultiplier (j+2)) ≠ cardioidParam (primaryMultiplier (n+2)) := by
    intro he
    have hu := primitive_primary (by omega : 1 < n+2)
    have hv := PrimaryLimbComponent.cardioid_circle_inj hn (hu.norm'_eq_one (by omega)) he
    rw [hv] at hb
    have hf := hu.unique hb
    omega
  rintro rfl
  exact h.away (CompanionWake.data (by omega : 1 < (j+1)+1)) (cardioid_boundary hn cardioid_image)
    hd (subset_closure g.side)

end LeanLibrary.AdjacentCuts
