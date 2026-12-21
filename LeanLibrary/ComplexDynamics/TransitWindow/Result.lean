module

public import LeanLibrary.ComplexDynamics.TransitWindow.Density

/-! TransitWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitWindow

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
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)
variable {x y z t w : ℂ} {m k : ℕ} {S : Set ℂ} {f : ℂ → ℂ}

open LeanLibrary.LiftedFamily

open LeanLibrary.JuliaPassage LeanLibrary.PathLimits
open LeanLibrary.RaySheet LeanLibrary.RayAgreement
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u : ℕ → ℂ} {A : J → ℂ} {c : ℂ}

open LeanLibrary.JuliaLevels

variable {m M i : ℕ} {a b : ℝ} {v : ℕ → ℂ}

/-- In particular, take m=M-2 for the interval in Proposition 6.4.
A positive lower bound at M gives the extra divergent lower bound
at M+1, including when m=M. -/
theorem geometric (hd : Tendsto d atTop atTop) (ha : 0 < a)
    (hh : ∀ᶠ n in atTop, ∀ s,
      a / factor (d n) M ≤ potential (plane (d n) (u n)) (P n s) ∧
      potential (plane (d n) (u n)) (P n s) ≤ b / factor (d n) m) :
    Window d u P m M a b := by
  have hp (n j : ℕ) : 0 < factor n j := by unfold factor; positivity
  have he : ∀ᶠ n in atTop, ∀ s, a ≤ height (d n) (u n) M (P n s) ∧
      height (d n) (u n) m (P n s) ≤ b := by
    filter_upwards [hh] with i hi
    intro s
    exact ⟨(div_le_iff₀' (hp _ _)).mp (hi s).1,(le_div_iff₀' (hp _ _)).mp (hi s).2⟩
  refine ⟨fun _ h => he.mono (fun _ hi s => h.le.trans (hi s).1),
    fun _ h => he.mono (fun _ hi s => (hi s).2.trans h.le),?_⟩
  intro C
  have h₁ : Tendsto (fun n => d n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (d n)) hd
  have h₂ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp h₁
    ).atTop_mul_const ha
  filter_upwards [he,h₂.eventually (eventually_ge_atTop C)] with i hi hi'
  intro s
  have h' := mul_le_mul_of_nonneg_left (hi s).1
    (by positivity : 0 ≤ (2:ℝ)^(d i+1))
  refine le_trans hi' (h'.trans_eq ?_)
  unfold height factor
  rw [← mul_assoc,← pow_add,Nat.mul_succ,Nat.add_comm]

end LeanLibrary.TransitWindow
