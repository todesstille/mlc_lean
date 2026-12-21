module

public import LeanLibrary.ComplexDynamics.PrimaryRotationSize.Result

/-! The first layer for both signs and every logarithmic lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedPrimarySize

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

open LeanLibrary.PrimaryRotationSize

open LeanLibrary.FixedDepth LeanLibrary.HighTypeLimb LeanLibrary.RationalAttachments
variable {θ : ℚ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}

theorem in_mirror (hx : x ∈ mandelbrotSet) : conj x ∈ mandelbrotSet := by
  rw [mem_mandelbrotSet_iff,Polynomial.mem_filledJuliaSet_iff,
    eval_quadraticPoly_eq_quadraticMap] at hx ⊢
  have hc : Continuous (conj : ℂ → ℂ) := continuous_star
  apply (hx.isCompact_closure.image hc).isBounded.subset
  rintro _ ⟨i,rfl⟩
  dsimp only
  rw [CuspMirror.conjugate_orbit]
  exact mem_image_of_mem _ (subset_closure (mem_range_self i))

def reflect : ℂ ≃ₜ ℂ where
  toFun x := -conj x
  invFun x := -conj x
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_star.neg
  continuous_invFun := continuous_star.neg

theorem twice (x : ℂ) : reflect (reflect x) = x := reflect.left_inv x

theorem reflect_iso : Isometry reflect := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (-conj x) (-conj y) = _
  rw [dist_neg_neg,dist_eq_norm,← map_sub,norm_conj,dist_eq_norm]

theorem parameter (x : ℂ) : param (reflect x) = conj (param x) := by
  have ht : turn (reflect x) = conj (turn x) := by
    change cexp (kappa * -conj x) = conj (cexp _)
    rw [← Complex.exp_conj,map_mul,kappa]
    simp [map_ofNat]
  simp [param,ht,CardioidPortrait.cardioidParam,map_ofNat]

theorem on_punctured (x : ℂ) : MapsTo reflect (RotationSheets.punctured x)
    (RotationSheets.punctured (reflect x)) := by
  intro y hy
  refine ⟨show param (reflect y) ∈ mandelbrotSet from ?_,?_⟩
  · rw [parameter]
    exact in_mirror hy.1
  exact fun h => hy.2 (reflect.injective h)

theorem image_punctured (x : ℂ) :
    reflect '' RotationSheets.punctured x = RotationSheets.punctured (reflect x) := by
  apply Subset.antisymm (on_punctured x).image_subset
  intro y hy
  have h := on_punctured _ hy
  rw [twice] at h
  exact ⟨_,h,twice _⟩

theorem image_limb (h : BoundedLimb x V) : BoundedLimb (reflect x) (reflect '' V) := by
  obtain ⟨hb,z,hz,rfl⟩ := h
  refine ⟨reflect_iso.lipschitzWith.isBounded_image hb,_,on_punctured _ hz,?_⟩
  rw [reflect.image_connectedComponentIn hz,image_punctured]

theorem twice_set (V : Set ℂ) : reflect '' (reflect '' V) = V := by
  rw [image_image]
  simp [twice]

end LeanLibrary.SignedPrimarySize
