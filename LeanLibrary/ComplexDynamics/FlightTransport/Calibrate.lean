module

public import LeanLibrary.ComplexDynamics.FlightTransport.Entry

/-! FlightTransport — Calibrate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightTransport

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

def endPoint (u v : ℕ → ℂ) (j : ℕ × ℕ) :=
  change j.2 (sample u j.2) (v j.2) (j.2+1-j.1)

def mass (j : ℕ × ℕ) : ℂ :=
  (weight j.2 (j.2+1-j.1):ℂ) - weight j.2 j.1

theorem drift_out (m : ℕ) :
    Tendsto (fun n => (drift n (n+1-m):ℂ)) atTop (𝓝 ((out m:ℂ)^2)) := by
  have hh := ((out_limit m).pow 2).add (speed_zero.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  rw [← ofReal_pow]
  exact continuous_ofReal.continuousAt.tendsto.comp hh

theorem calibrate (m : ℕ) :
    Tendsto (fun n => change n (sample (fun _ => base+1) n) 0 (n+1-m)) atTop (𝓝 1) := by
  have hh := (((offset (tendsto_const_nhds (x := base+1)) m).sub_const (1/2)).sub
    (continuous_ofReal.continuousAt.tendsto.comp (out_limit m))).div (drift_out m)
    (pow_ne_zero _ (ofReal_ne_zero.mpr (out_pos m).ne'))
  have he : trace (base+1-m)-1/2-(out m:ℂ) = (out m : ℂ)^2 := by
    rw [show base+1-m = base-m+1 by ring,trace_step,out_trace,at_cusp,quadraticMap]
    ring
  rw [he,div_self (pow_ne_zero _ (ofReal_ne_zero.mpr (out_pos m).ne'))] at hh
  exact hh

theorem measured :
    Tendsto (endPoint (fun _ => base+1) (fun _ => 0)) nested (𝓝 1) :=
  twice (f := fun m n => change n (sample (fun _ => base+1) n) 0 (n+1-m))
    (g := fun _ => 1) calibrate tendsto_const_nhds

theorem small_error (R : ℝ) :
    Tendsto (fun j : ℕ × ℕ => R*(flight j.2 (j.2+1-j.1) - flight j.2 j.1))
      nested (𝓝 0) := by
  simpa only [sub_zero,mul_zero] using (late_zero.sub early_zero).const_mul R

end LeanLibrary.FlightTransport
