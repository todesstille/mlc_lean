module

public import LeanLibrary.ComplexDynamics.LimbParameterTransfer.Speed

/-! LimbParameterTransfer — Chords. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbParameterTransfer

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

open LeanLibrary.SignedPrimarySize

open LeanLibrary.SignedPrimarySize LeanLibrary.Tuning LeanLibrary.SatelliteNesting
variable {E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i}
variable {c e : ℂ} {C : ℝ} {S : Set ℂ} {R : ℝ}

theorem reaches (c : ℂ) (hc : c ∈ RotationSheets.outside) : ∃ x, param x = c := by
  have hs : SheetVertex.Sign 1 := Or.inl rfl
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le (branch_size hc hs))
  refine ⟨Complex.log (branch 1 c) / kappa,?_⟩
  rw [param,turn,mul_div_cancel₀ _ kappa_size.2.2,Complex.exp_log hn,branch_value hs]

theorem angle_order_bound (hθ : 1 < θ.den) : 1/(θ.den:ℝ)^2 ≤ ‖(θ:ℂ)‖ := by
  have hn : θ.num ≠ 0 := Rat.num_ne_zero.mpr (by rintro rfl;norm_num at hθ)
  have he : (1:ℝ) ≤ |(θ.num:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |θ.num| by have h := abs_pos.mpr hn;omega)
  have hp : (1:ℝ) < θ.den := by exact_mod_cast hθ
  rw [Complex.norm_ratCast,Rat.cast_def,abs_div,abs_of_pos (by linarith : 0 < (θ.den:ℝ))]
  apply le_trans (one_div_le_one_div_of_le (by linarith : 0 < (θ.den:ℝ)) (by nlinarith))
  exact div_le_div_of_nonneg_right he (by positivity)

theorem chord (h : FromMain ang (mH,roots)) (E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i)
    (hy : param y = roots n) (hV : BoundedLimb y V)
    (hc : c ∈ sectorBody E n) (he : e ∈ sectorBody E n) :
    ∃ z w : ℂ, param z = c ∧ param w = e ∧ ‖turn z‖ ≤ 4 ∧ ‖turn w‖ ≤ 4 ∧ dist z w ≤ diam V := by
  have hw := (E n).data.wake
  have ht := satellite_two h.2 h.1 E n
  dsimp only at ht
  unfold sectorBody at hc he
  rw [← hy] at hw ht hc he
  obtain ⟨hu,hh⟩ := image hw ht hV
  have hm := turn_external hw
  have h₀ : insert y V ⊆ closure V := insert_subset hu subset_closure
  have h₁ := hm hc
  have h₂ := hm he
  rw [← hh] at hc he
  obtain ⟨z,hz,rfl⟩ := hc
  obtain ⟨w,hw',rfl⟩ := he
  exact ⟨z,w,rfl,rfl,external h₁,external h₂,
    (dist_le_diam_of_mem hV.1.closure (h₀ hz) (h₀ hw')).trans_eq (diam_closure V)⟩

def UpperAt (a : ℕ → ℚ) (roots : ℕ → ℂ) (n : ℕ) (C : ℝ) :=
  ∀ y, param y = roots n → ∀ V, BoundedLimb y V →
    diam V ≤ C/(chainPeriod a (n+1):ℝ)^2

theorem lift_chord (h : FromMain ang (mH,roots)) (E : (i : ℕ) → LevelSector (chainPeriod ang) mH ang roots i)
    (hb : UpperAt ang roots n C)
    (hc : c ∈ sectorBody E n) (he : e ∈ sectorBody E n) :
    ∃ z w : ℂ, param z = c ∧ param w = e ∧ ‖turn z‖ ≤ 4 ∧ ‖turn w‖ ≤ 4 ∧
      dist z w ≤ C/(chainPeriod ang (n+1):ℝ)^2 := by
  have hw := (E n).data.wake
  obtain ⟨y,hy⟩ := reaches (roots n) (turn_external hw (vertex_closed hw))
  obtain ⟨V,hV,_⟩ := unique_satellite h n hy
  obtain ⟨z,w,h₁,h₂,h₃,h₄,h₅⟩ := chord h E hy hV hc he
  exact ⟨z,w,h₁,h₂,h₃,h₄,h₅.trans (hb _ hy _ hV)⟩

end LeanLibrary.LimbParameterTransfer
