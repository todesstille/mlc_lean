module

public import LeanLibrary.ComplexDynamics.JuliaLevels.Result

/-! Level and height ranges in Kapiamba (v1), Proposition 3.5. -/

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

/-- In this chart one transit takes n+1 physical iterates. -/
def factor (n k : ℕ) := (2:ℝ)^((n+1)*k)
def height (n : ℕ) (u : ℂ) (k : ℕ) (w : ℂ) := factor n k * potential (plane n u) w
def value (t : ℂ) (k : ℕ) (w : ℂ) := potential (1/4) ((lavaurs t)^[k] w)
def escaping (t : ℂ) (k : ℕ) := {w | ready t k w ∧ 0 < value t k w}

theorem height_limit (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hv : Tendsto v atTop (𝓝 w)) (hr : ready t k w) :
    Tendsto (fun n => height (d n) (u n) k (v n)) atTop (𝓝 (value t k w)) := by
  have ha := LavaursCapture.iterates hd hu hv hr
  have hh := continuous_green_pair.continuousAt.tendsto.comp
    ((to_cusp hd hu).prodMk_nhds ha)
  apply hh.congr
  intro i
  simp only [comp_apply,pass,← iterate_mul,quadratic_height,height,factor]

theorem gap (hd : Tendsto d atTop atTop) (hk : k < m)
    (ht : Tendsto (fun n => height (d n) (u n) k (v n)) atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => height (d n) (u n) m (v n)) atTop atTop := by
  have hi : Tendsto (fun n => (d n+1)*(m-k)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hd
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have he := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp hi
  have hh := he.atTop_mul_const (half_pos ha)
  refine tendsto_atTop_mono' _ ?_ hh
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self ha))] with i h
  have hh' : height (d i) (u i) m (v i) =
      (2:ℝ)^((d i+1)*(m-k)) * height (d i) (u i) k (v i) := by
    unfold height factor
    rw [← mul_assoc,← pow_add,← Nat.mul_add,Nat.sub_add_cancel hk.le]
  rw [hh']
  exact mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity : 0 ≤ (2:ℝ)^((d i+1)*(m-k)))

end LeanLibrary.TransitWindow
