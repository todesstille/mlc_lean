module

public import LeanLibrary.ComplexDynamics.FlightTransport.Mass

/-! FlightTransport — Result. -/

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

/-- In the inner limit the derivative with respect to the incoming
coordinate and the derivative with respect to phase are both one. -/
theorem transfer (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w))
    (hw : incoming w s) :
    Tendsto (endPoint u v) nested (𝓝 (s+(t-base))) := by
  have hs : slope₀ ≠ 0 := by unfold slope₀;exact div_ne_zero (neg_ne_zero.mpr
    (pow_ne_zero _ kappa_size.2.2)) (by norm_num)
  have hh := (linear hu hv hw).add (mass_limit.mul ((driven hu).comp second_time))
  rw [inv_mul_cancel_left₀ hs] at hh
  exact hh.congr fun j => sub_add_cancel _ _

/-- A moving starting point and the critical point at the displaced
phase have vanishing difference in the outgoing normalized coordinate. -/
theorem matched (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w))
    (hw : incoming w s) :
    Tendsto (fun j => endPoint u v j - endPoint (fun _ => t+s) (fun _ => 0) j)
      nested (𝓝 0) := by
  have hh := (transfer hu hv hw).sub (transfer (tendsto_const_nhds (x := t+s))
    (tendsto_const_nhds (x := (0:ℂ))) origin)
  rwa [show s + (t-base) - (0+(t+s-base)) = 0 by abel] at hh

end LeanLibrary.FlightTransport
