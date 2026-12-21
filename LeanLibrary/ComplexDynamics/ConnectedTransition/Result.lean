module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Perfect
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Neighborhood
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Accumulate
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Continue
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Adjacent
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Representative
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Narrow
public import LeanLibrary.ComplexDynamics.ConnectedTransition.Fixed

public section
noncomputable section

namespace LeanLibrary.ConnectedTransition

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift

variable {f R : ℂ → ℂ} {V S U : Set ℂ} {P : PetalData f V} {k : ℕ} {y : ℂ}

theorem piece_identity (h : ConnectedPiece P k S) (g : Projected P k S R U)
    (hy : y ∈ S) (hu : project P y ∈ U) : CommutesAt P R k y := by
  have hc := h.crosses y hy
  have hf := no_isolated h.connected h.nontrivial hy
  have he := stays_projected g.openDomain hc.start hu
  exact continue_piece hc (g.analytic _ hu) (accumulating_equation g hf he)

theorem connected_restriction (h : ConnectedPiece P k S) (g : Projected P k S R U) :
    AnalyticRestriction P k R U := by
  refine ⟨h.positive,g.analytic,?_⟩
  intro x hx hn
  obtain ⟨z,hz,hp⟩ := nonzero_rep g hx hn
  have hu : project P z ∈ U := by rw [hp]; exact hx
  exact ⟨z,h.crosses z hz,hp,germ_adjacent (piece_identity h g hz hu)⟩

end LeanLibrary.ConnectedTransition
