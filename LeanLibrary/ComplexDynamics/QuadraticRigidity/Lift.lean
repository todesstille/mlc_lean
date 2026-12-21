module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Defs

public section

namespace LeanLibrary.QuadraticRigidity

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

theorem lift_approach {c x : ℂ} {g : ℂ → ℂ} {b : ℕ → ℂ} (h : ExteriorChart c g)
    (hx : x ∈ filled c) (hb : ∀ n, b n ∈ outside c) (hl : Tendsto b atTop (𝓝 x)) :
    Approach (fun n => diskCoord g (b n)) := by
  -- BEGIN PROOF
  have hm (n : ℕ) := coord_maps h (hb n)
  refine ⟨hm, ?_⟩
  have he (n : ℕ) : depth (diskCoord g (b n)) = potential c (b n) := by
    have hp := exact_potential h.toExternalSeries (hm n)
    rw [(inverse_on h).2 (hb n)] at hp
    exact hp.symm
  have hzero : potential c x = 0 := potential_zero.mpr hx
  have hp := (continuous_potential c).continuousAt.tendsto.comp hl
  simpa only [he, Function.comp_def, hzero] using hp
  -- END PROOF

end LeanLibrary.QuadraticRigidity
