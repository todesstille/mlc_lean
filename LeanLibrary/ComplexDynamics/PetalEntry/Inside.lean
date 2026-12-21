module

public import LeanLibrary.ComplexDynamics.PetalEntry.Defs

public section

namespace LeanLibrary.PetalEntry

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate

theorem plane_gain {h : ℂ → ℂ} {z : ℂ} {R : ℝ} (hr : outerRadius < R)
    (hh : h ∈ baseClass) (hz : z ∈ attracting h R)
    (hg : ∀ w : ℂ, ‖w‖ ≤ radius → w ≠ 0 → (transit h w).re + 1/2 ≤ (transit h (h w)).re) :
    h z ∈ attracting h R ∧ (transit h z).re + 1/2 ≤ (transit h (h z)).re := by
  -- BEGIN PROOF
  obtain ⟨hn, hs⟩ := attracting_size hh hr hz
  have hgain := hg z hs hn
  have hz' : R < (transit h z).re := hz
  have himage : R < (transit h (h z)).re := by linarith
  exact ⟨himage, hgain⟩
  -- END PROOF

end LeanLibrary.PetalEntry
