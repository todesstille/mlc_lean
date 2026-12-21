module

public import LeanLibrary.ComplexDynamics.FlightTransport.Driver

/-! FlightTransport — Entry. -/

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

def displacement (w : ℂ) (k : ℕ) :=
  ((quadraticMap (1/4))^[k] w - 1/2 - entry k) / ((entry k:ℂ)^2)

def incoming (w s : ℂ) := Tendsto (displacement w) atTop (𝓝 s)

theorem origin : incoming 0 0 := by
  have he (k : ℕ) : (quadraticMap (1/4))^[k] 0 = 1/2 + (entry k:ℂ) := by
    induction k with
    | zero => norm_num [RealPassage.entry]
    | succ k ih =>
      have h : entry (k+1) = entry k + entry k^2 := by
        simp [RealPassage.entry,iterate_succ_apply',RealPassage.advance]
      rw [iterate_succ_apply',ih,h,quadraticMap]
      push_cast
      ring
  exact tendsto_const_nhds.congr fun k => by rw [displacement,he];ring

theorem finite_orbit (hc : Tendsto X atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 w)) (j : ℕ) :
    Tendsto (fun n => (quadraticMap (X n))^[j] (v n)) atTop
      (𝓝 ((quadraticMap c)^[j] w)) := by
  induction j with
  | zero => exact hv
  | succ j ih =>
    simp only [iterate_succ_apply']
    exact (ih.pow 2).add hc

theorem early_limit (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w))
    (hw : incoming w s) :
    Tendsto (fun j : ℕ × ℕ => change j.2 (sample u j.2) (v j.2) j.1) nested (𝓝 s) := by
  refine twice (f := fun m n => change n (sample u n) (v n) m) (fun m => ?_) hw
  have hf := entry_limit m
  have hd : Tendsto (fun n => (drift n m:ℂ)) atTop (𝓝 ((entry m:ℂ)^2)) := by
    have hh := (hf.pow 2).add (speed_zero.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hh
    rw [← ofReal_pow]
    exact continuous_ofReal.continuousAt.tendsto.comp hh
  exact (((finite_orbit (sample_limit hu) hv m).sub_const (1/2)).sub
    (continuous_ofReal.continuousAt.tendsto.comp hf)).div hd
      (pow_ne_zero _ (ofReal_ne_zero.mpr (entry_estimate m).2.ne))

theorem out_trace (m : ℕ) : trace (base - m) = (out m:ℂ)+1/2 := by
  refine tendsto_nhds_unique (offset phase_limit m) ?_
  refine ((continuous_ofReal.continuousAt.tendsto.comp (out_limit m)).add_const (1/2)).congr ?_
  intro n
  unfold sample plane
  rw [show angle n (realPhase n) = realAngle n by simp [angle,realPhase],orbit_real]
  rfl

end LeanLibrary.FlightTransport
