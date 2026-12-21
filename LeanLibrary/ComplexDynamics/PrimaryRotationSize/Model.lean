module

public import LeanLibrary.ComplexDynamics.PrimaryCubicUpper.Result

/-! The primary limb in rotation coordinates, on every sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimaryRotationSize

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

open LeanLibrary.TransitFlip LeanLibrary.CuspChart LeanLibrary.JuliaLevels LeanLibrary.PathLimits LeanLibrary.LavaursBoundary

open LeanLibrary.PhaseTargets LeanLibrary.CuspMirror LeanLibrary.MirrorLine
open LeanLibrary.LogarithmicRotation LeanLibrary.PrimaryExitLimit
open LeanLibrary.HyperbolicComponents
open scoped ComplexConjugate
variable {B a : ℝ} {D p n : ℕ}
open LeanLibrary.CriticalShot LeanLibrary.LiftedFamily


open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.RationalSatelliteChains LeanLibrary.RotationTree LeanLibrary.SatelliteTower
open LeanLibrary.PrimaryCubicUpper LeanLibrary.RotationInverse
variable {x y : ℂ} {V : Set ℂ}

def limb (p : ℕ) := closedWake (firstAngle p) (2*firstAngle p) (plane p 0)

theorem two (hp : 1 < p) : AtMostTwo (mandelbrotSet \ {plane p 0}) := by
  have hw := TruncatedWake.primary hp
  apply cardioid_two (BottomCut.upper_cardioid (by simp))
  refine ⟨subset_closure (vertex_closed hw).1,fun h => ?_⟩
  have hh := hw.left.eventually (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and hh).exists
  have hn := parameter_ray_height (direction_norm (firstAngle p)) (show 0 < t from ht)
  exact (show 0 < t from ht).ne' (hn.symm.trans ((height_membership _).mpr he))

theorem model (hp : 1 < p) (hx : param x = plane p 0) :
    (∃! V, BoundedLimb x V) ∧ ∀ V, BoundedLimb x V →
      x ∈ closure V ∧ MapsTo param (insert x V) (limb p) := by
  have hw := TruncatedWake.primary hp
  have ht := two hp
  unfold limb
  rw [← hx] at hw ht ⊢
  obtain ⟨_,D,hD,hu,hx',hi,_⟩ := LimbSheets.classify hw ht
  refine ⟨⟨D,hD,hu⟩,fun V hV => ?_⟩
  rw [hu V hV]
  refine ⟨hx',?_⟩
  rintro y (rfl|hy)
  · exact vertex_closed hw
  apply inner_closed hw
  rw [← hi]
  exact mem_image_of_mem param hy

theorem nonzero (hp : 1 < p) (hx : param x ∈ limb p) : x ≠ 0 := by
  have hn : param x ≠ 1/4 := (turn_external (TruncatedWake.primary hp) hx).2
  rintro rfl
  apply hn
  norm_num [param,CardioidPortrait.cardioidParam,turn]

def phase (p : ℕ) (u : ℂ) := (p:ℂ)-u⁻¹

theorem back (p : ℕ) (x : ℂ) : angle p (phase p x) = x := by simp [angle,phase]

theorem anchored (hp : 1 < p) (hV : BoundedLimb (angle p 0) V) :
    IsPreconnected (insert (angle p 0) V) ∧ MapsTo param (insert (angle p 0) V) (limb p) ∧
      ContinuousOn (phase p) (insert (angle p 0) V) := by
  obtain ⟨h,h'⟩ := (model hp (x := angle p 0) rfl).2 V hV
  exact ⟨(BoundedTransfer.connected_limb hV).subset_closure (subset_insert _ _)
    (insert_subset h subset_closure),h',continuousOn_const.sub (continuousOn_id.inv₀
      (fun z hz => nonzero hp (h' hz)))⟩

end LeanLibrary.PrimaryRotationSize
