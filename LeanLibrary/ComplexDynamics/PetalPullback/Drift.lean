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

theorem chart_motion {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) (k : ℕ) :
    MapsTo (C.F^[k]) (halfDomain C.R) (halfDomain C.R) ∧
    ContinuousOn (C.F^[k]) (halfDomain C.R) := by
  -- BEGIN PROOF
  have hm : MapsTo C.F (halfDomain C.R) (halfDomain C.R) := C.coord.mapsTo
  have hc : ContinuousOn C.F (halfDomain C.R) := C.diff.continuousOn
  exact ⟨hm.iterate k, hc.iterate hm k⟩
  -- END PROOF

end LeanLibrary.PetalPullback
