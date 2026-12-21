module

public import LeanLibrary.ComplexDynamics.RotationInverse.Cauchy
public import LeanLibrary.ComplexDynamics.RotationInverse.Deviation
public import LeanLibrary.ComplexDynamics.RotationInverse.Control
public import LeanLibrary.ComplexDynamics.RotationInverse.Remainder
public import LeanLibrary.ComplexDynamics.RotationInverse.Center
public import LeanLibrary.ComplexDynamics.RotationInverse.Length
public import LeanLibrary.ComplexDynamics.RotationInverse.Chain
public import LeanLibrary.ComplexDynamics.RotationInverse.Reciprocal
public import LeanLibrary.ComplexDynamics.RotationInverse.Error
public import LeanLibrary.ComplexDynamics.RotationInverse.Slope
public import LeanLibrary.ComplexDynamics.RotationInverse.Unique

public section
noncomputable section

namespace LeanLibrary.RotationInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

variable {H : Family} {r : ℝ} {b : ℂ → ℂ}

theorem branch_of_jet (h : MinusJet b r) : Branch b (localInv b (scaleR r)) r := by
  have hd := fun z hz => jet_deviation h (fun _ hw => jet_second h hw) (z := z) hz
  have hc := jet_control h hd
  have hi := inverse_disk hc
  obtain ⟨ha, he, hm⟩ := recenter h.zero hi
  have hs : ∀ z ∈ ball (0 : ℂ) (targetR r), ‖localInv b (scaleR r) z‖ ≤ 2 * ‖z‖ :=
    fun _ hz => inverse_length h hi (hm hz) (he hz)
  refine ⟨h.pos,ha,he,hs,?_,?_⟩
  · intro z hz
    exact inverse_error h.pos (he hz) (hs z hz) (jet_value h hd (hm hz))
  · intro z hz
    have hx := ball_subset_closedBall (hm hz)
    have hp := inverse_product he hz (hc.analytic _ hx) (ha _ hz)
    exact inverse_slope h.pos (hs z hz) (hd _ hx)
      (reciprocal_error hp (deriv_separation hc hx).1)

theorem beta_inverse (hr : SmallAngles r) (hh : HolomorphicBase H r) :
    Branch (betaFamily H) (chi H r) r := by
  obtain ⟨ha,hz,hd,hb⟩ := beta_data hr hh
  exact branch_of_jet ⟨hr.pos,ha,hz,hd,hb⟩

end LeanLibrary.RotationInverse
