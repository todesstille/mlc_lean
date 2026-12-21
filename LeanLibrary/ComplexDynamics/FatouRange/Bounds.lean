module

public import LeanLibrary.ComplexDynamics.FatouRange.Defs

public section

namespace LeanLibrary.FatouRange

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

theorem disk_estimate {ψ : ℂ → ℂ} {R : ℝ} (hr : 13 ≤ R) (ha : AbelDisk ψ 0 1 R) :
    ‖deriv ψ 0 - 1‖ ≤ 4/R ∧ IsSchlicht (rescale ψ 0 R) := by
  -- BEGIN PROOF
  exact ⟨by simpa only [sub_self, norm_zero, mul_zero, add_zero] using large_disk_error ha hr,
    (scaled_data ha).1⟩
  -- END PROOF

end LeanLibrary.FatouRange
