module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Domain
public import LeanLibrary.ComplexDynamics.ImmediateRegion.Back
public import LeanLibrary.ComplexDynamics.ImmediateRegion.Root
public import LeanLibrary.ComplexDynamics.ImmediateRegion.Sign
public import LeanLibrary.ComplexDynamics.ImmediateRegion.Range
public import LeanLibrary.ComplexDynamics.ImmediateRegion.Local

public section
noncomputable section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem region_step {R : ℝ} {c w z : ℂ} {A : Set ℂ} {G : ℂ → ℂ}
    (h : WholeRegion c A) (hn : c ∉ A) (hw : w ∈ halfDomain R) (hz : z ∈ A)
    (hg : DifferentiableOn ℂ G (halfDomain R)) (hi : MapsTo G (halfDomain R) A)
    (he : G w = quadraticMap c z) :
    ∃ H, DifferentiableOn ℂ H (halfDomain R) ∧ MapsTo H (halfDomain R) A ∧ H w = z ∧
      ∀ t ∈ halfDomain R, quadraticMap c (H t) = G t := by
  obtain ⟨ho,hs,hc⟩ := domain_data R
  obtain ⟨B,hb,hf⟩ := half_root (c := c) ho hc hg (fun _ ht e => hn (e ▸ hi ht))
  obtain ⟨H,hd,ha,hk⟩ := half_sign hw hb hf he
  exact ⟨H,hd,lift_in_region (H := H) h hs hw (ha.symm ▸ hz) hd.continuousOn hi hk
    (interior_pull c),ha,hk⟩

end LeanLibrary.ImmediateRegion
