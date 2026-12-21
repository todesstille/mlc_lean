module

public import LeanLibrary.ComplexDynamics.PetalPullback.Defs

public section

namespace LeanLibrary.PetalPullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit

theorem chart_identity {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) (k : ℕ) :
    ∀ z ∈ halfDomain C.R, z.re + (k:ℝ)/2 ≤ (C.F^[k] z).re ∧
      C.ι (C.F^[k] z) = (quadraticMap c)^[n*k] (C.ι z) := by
  -- BEGIN PROOF
  intro z hz
  exact iterate_chart C (fun _ hw => half_plane_drift C hw) k hz
  -- END PROOF

end LeanLibrary.PetalPullback
