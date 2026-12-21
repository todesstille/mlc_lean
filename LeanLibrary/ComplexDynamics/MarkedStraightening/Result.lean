module

public import LeanLibrary.ComplexDynamics.MarkedStraightening.Domain
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Image
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Membership
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Commutation
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Properties
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Germ
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Orientation

public section
noncomputable section

namespace LeanLibrary.MarkedStraightening

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity
open LeanLibrary.PositiveOrientation

variable {p : ℂ → ℂ} {K : Set ℂ} {c x : ℂ} {F G : ℂ ≃ₜ ℂ} {m : ℕ} {r : ℝ}

theorem transition_germ (hc : c ∈ mandelbrotSet)
    (hF : Straightens p K c F) (hG : Straightens p K c G)
    (hd : Direct (transition F G)) :
    ∃ V, GermData c V (transition F G) := by
  obtain ⟨U,ho,hu,he⟩ := joint_domain hF hG
  obtain ⟨hv,hs⟩ := image_neighborhood hF ho hu
  exact ⟨_,assemble_germ hc hd (transition_properties F G).1 hv hs
    (transition_filled hF hG) (transition_commutes he)⟩

theorem agree_on_julia (hc : c ∈ mandelbrotSet)
    (hF : Straightens p K c F) (hG : Straightens p K c G)
    (hd : Direct (transition F G)) (hx : F x ∈ Dynamics.juliaSet (quadraticMap c)) :
    G x = F x := by
  obtain ⟨V,hv⟩ := transition_germ hc hF hG hd
  exact ((transition_properties F G).2.2 x).symm.trans (fixes_julia hc hv hx)

theorem agree_on_mark (hc : c ∈ mandelbrotSet)
    (hF : Straightens p K c F) (hG : Straightens p K c G)
    (hr : 0 < r) (hw : windingOne (transition F G) r)
    (hm : 0 < m) (hp : IsPeriodicPt (quadraticMap c) m (F x))
    (hrep : 1 < ‖deriv ((quadraticMap c)^[m]) (F x)‖) : G x = F x :=
  agree_on_julia hc hF hG (positive_transition hr hw) (repelling_in_julia hm hp hrep)

end LeanLibrary.MarkedStraightening
