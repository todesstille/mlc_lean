module

public import LeanLibrary.ComplexDynamics.SuccessiveCharts.Transfer

/-! SuccessiveCharts — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SuccessiveCharts

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

theorem adjacent (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G)
    (hs : secure F) (he : ∀ i, periodicDirection (d i+1) (θ i))
    (hf : MapsTo F half (escaping t k)) :
    MapsTo G half (escaping t (k+1)) ∧ ∀ z ∈ half, value t (k+1) (G z) = h + z.re := by
  apply G'.carries (show (1:ℂ) ∈ half by simp [half])
  intro i hi
  cases i with
  | zero => exact inside H G' hs (by simp [half] : (1:ℂ) ∈ half)
  | succ i =>
    have hz : (h:ℂ)+1 ∈ half := by
      show 0 < ((h:ℂ)+1).re
      rw [add_re,ofReal_re,one_re]; linarith [G'.nonnegative]
    rw [iterate_succ_apply,transfer H G' hs he (show (1:ℂ) ∈ half by simp [half])]
    exact (hf hz).1 i (Nat.lt_of_succ_lt_succ hi)

theorem precursor (G' : Profile d u θ (k+1) t h G) :
    Tendsto (fun n => height (d n) (u n) k 0) atTop (𝓝 0) := by
  refine (G'.critical.div_atTop (power_limit G'.times)).congr ?_
  intro n
  rw [height_succ,mul_div_cancel_right₀ _ (pos_factor _ _).ne']

theorem period (a : ℤ) (n : ℕ) :
    periodicDirection (n+1) (direction (a * firstAngle (n+1))) := by
  refine ⟨direction_norm _,?_⟩
  have hh : (1:ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  have he : (2:ℝ)^(n+1) * ((a:ℝ)*firstAngle (n+1)) = a*firstAngle (n+1)+a := by
    have := sub_ne_zero.mpr hh.ne'
    unfold firstAngle
    field_simp
    ring
  rw [squareIter,← direction_mul,Nat.cast_pow,Nat.cast_ofNat,he,ExteriorSector.direction_periodic]

def label (d : ℕ → ℕ) (a : ℤ) := fun i => direction (a * firstAngle (d i+1))

theorem second (ht : t.im = 0) {m : ℤ} (hm : m ≠ 0)
    (G' : Profile d u (label d m) 2 t h G) :
    MapsTo G half (escaping t 2) ∧ ∀ z ∈ half, value t 2 (G z) = h + z.re := by
  obtain ⟨l,F,hl,hf⟩ := BottcherWindow.extract G'.times G'.phases G'.unit (precursor (k := 1) G')
  have hs : secure F := by
    have h₀ : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    exact ⟨_,protected_segment (a := (m:ℝ)) hf ht h₀ 1⟩
  exact adjacent hf (subprofile G' hl.tendsto_atTop) hs
    (fun _ => period m _) (first_component (a := (m:ℝ)) hf).1

end LeanLibrary.SuccessiveCharts
