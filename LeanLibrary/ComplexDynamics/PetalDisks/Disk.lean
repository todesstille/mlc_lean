module

public import LeanLibrary.ComplexDynamics.PetalDisks.Defs

public section

namespace LeanLibrary.PetalDisks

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

theorem disk_height {z v : ℂ} {R : ℝ} {n : ℕ} (hr : 0 < R) (hd : deepEnough R n)
    (ht : 27/2 + n ≤ height z) (he : ‖(-v/2)⁻¹ - (-z/2)⁻¹‖ ≤ 16*R) :
    v ∈ petal := by
  -- BEGIN PROOF
  have hb := (Complex.re_le_norm ((-z/2)⁻¹ - (-v/2)⁻¹)).trans
    (by simpa only [norm_sub_rev] using he : ‖(-z/2)⁻¹ - (-v/2)⁻¹‖ ≤ 16*R)
  rw [Complex.sub_re] at hb
  change height z - height v ≤ 16*R at hb
  change 27/2 ≤ height v
  unfold deepEnough at hd
  linarith
  -- END PROOF

end LeanLibrary.PetalDisks
