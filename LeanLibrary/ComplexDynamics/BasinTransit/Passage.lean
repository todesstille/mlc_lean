module

public import LeanLibrary.ComplexDynamics.BasinTransit.Pair

/-! BasinTransit — Passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BasinTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

theorem compare (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w)) (hw : incoming w s) :
    ∃ J : ℕ, Tendsto (fun n => (quadraticMap (sample u n))^[n+1-J] (v n)) atTop
      (𝓝 (trace (t+s-J))) := by
  obtain ⟨J,hJ⟩ := pair hu hv hw
  have hh := (drift_out J).mul hJ
  rw [mul_zero] at hh
  have ht := hh.add (offset (tendsto_const_nhds (x := t+s)) J)
  rw [zero_add] at ht
  refine ⟨J,ht.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (drift n (n+1-J):ℂ) * (stage u v J n - stage (fun _ => t+s) (fun _ => 0) J n) +
    (quadraticMap (sample (fun _ => t+s) n))^[n+1-J] 0 = _
  rw [stage,stage,recover hn,recover hn]
  ring

theorem advance_trace (t : ℂ) (J : ℕ) :
    (quadraticMap (1/4))^[J] (trace (t-J)) = trace t := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [iterate_succ_apply,Nat.cast_succ,← at_cusp,← trace_step,
      show t-(↑J+1)+1 = t-J by ring,at_cusp]
    exact ih

/-- At the exact incoming displacement, the n+1 iterates converge to the
same entire transit profile evaluated at the sum of the two phases. -/
theorem transit (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w)) (hw : incoming w s) :
    Tendsto (fun n => (quadraticMap (sample u n))^[n+1] (v n)) atTop (𝓝 (trace (t+s))) := by
  obtain ⟨J,hJ⟩ := compare hu hv hw
  have hh := finite_orbit (sample_limit hu) hJ J
  rw [advance_trace] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop J] with n hn
  rw [← iterate_add_apply,Nat.add_sub_of_le (by omega : J ≤ n+1)]

end LeanLibrary.BasinTransit
