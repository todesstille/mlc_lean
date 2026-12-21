module

public import LeanLibrary.ComplexDynamics.GermTransfer.Defs

public section

namespace LeanLibrary.GermTransfer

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

theorem ratio_continuous {g j A B D : ℂ → ℂ} {S V : Set ℂ}
    (he : ContinuousOn (externalPoint g) V) (hu : MapsTo (externalPoint g) V S)
    (hv : V ⊆ puncturedBall) (hj : ContinuousOn j V) (hm : MapsTo j V puncturedBall)
    (ha : ContinuousOn A S) (hb : ContinuousOn B unitBall) (hd : ContinuousOn D unitBall) :
    ContinuousOn (fun z => B (j z) - A (externalPoint g z) - D z) V := by
  -- BEGIN PROOF
  have hB := hb.comp hj (fun _ hz ↦ (hm hz).1)
  have hA := ha.comp he hu
  have hD := hd.mono (fun _ hz ↦ (hv hz).1)
  exact (hB.sub hA).sub hD
  -- END PROOF

end LeanLibrary.GermTransfer
