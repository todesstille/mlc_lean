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

theorem piece_ratio_log {W : Set ℂ} {r a b : ℂ} {R ε : ℝ} (ho : IsOpen W)
    (hg : AgreesAway (frontier W) r R ε) (hr : 0 < R)
    (ha : a ∈ ball r (R/4)) (hb : b ∈ ball r (R/4))
    (ha' : a ∈ ball r ε) (hb' : b ∈ ball r ε) (hn : NormalRatio W a b) :
    HasRatioLog a b (frontier W ∪ (ball r R)ᶜ) := by
  -- BEGIN PROOF
  obtain ⟨L, hL, he, ht⟩ := hn
  have hsub : frontier W ⊆ Wᶜ := by
    intro z hz
    rw [ho.frontier_eq] at hz
    exact hz.2
  obtain ⟨hfar, hfarExp⟩ := principal_far hr ha hb
  have hfront := hL.mono hsub
  have hfrontExp : ∀ z ∈ frontier W, Complex.exp (L z) = pointRatio a b z :=
    fun z hz => he z (hsub hz)
  exact closed_union_log isClosed_frontier isOpen_ball.isClosed_compl hfront hfar
    (hg a ha' b hb' L hfront hfrontExp ht) hfrontExp hfarExp
  -- END PROOF

end LeanLibrary.LocalWake
