module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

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

theorem map_on_collar {c : ℂ} {U : Set ℂ} {g H : ℂ → ℂ} {T : ℝ}
    (hc : c ∈ mandelbrotSet) (h : ExteriorChart c g) (p : GermData c U H)
    (ht : 0 < T) (hu : MapsTo (externalPoint g) (collar T) U) :
    CollarMap T (transport g H) := by
  -- BEGIN PROOF
  have hv : collar T ⊆ puncturedBall := fun _ hz => hz.1
  have hm := physical_maps h p hv hu
  exact ⟨ht, transport_continuous h p hv hu hm, (transport_maps h hm).1,
    transport_ratio hc h p hv hu, fun _ hz => transport_squares h p (hv hz) (hu hz)⟩
  -- END PROOF

end LeanLibrary.ExteriorCollar
