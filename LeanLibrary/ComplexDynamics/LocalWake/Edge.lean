module

public import LeanLibrary.ComplexDynamics.LocalWake.Defs

public section

namespace LeanLibrary.LocalWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument
open LeanLibrary.RayRatioAgreement
open LeanLibrary.WakeBoundary LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.CommonParameterTip
open LeanLibrary.DynamicalRays

theorem local_piece_edge {W : Set ℂ} {r a : ℂ} {R : ℝ} (ho : IsOpen W)
    (ha : a ∈ cutDisk Wᶜ r R) :
    frontier (connectedComponentIn (cutDisk Wᶜ r R) a) ⊆ frontier W ∪ (ball r R)ᶜ := by
  -- BEGIN PROOF
  have hs : connectedComponentIn (cutDisk Wᶜ r R) a ⊆ W := by
    intro z hz
    exact not_not.mp (connectedComponentIn_subset (cutDisk Wᶜ r R) a hz).2
  intro z hz
  rcases piece_edge ho.isClosed_compl ha hz with hW | hR
  · left
    rw [frontier, ho.interior_eq]
    exact ⟨closure_mono hs (frontier_subset_closure hz), hW⟩
  · exact Or.inr hR
  -- END PROOF

end LeanLibrary.LocalWake
