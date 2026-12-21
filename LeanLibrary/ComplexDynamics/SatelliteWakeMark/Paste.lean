module

public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Defs

public section

namespace LeanLibrary.SatelliteWakeMark

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters

theorem paste_boundary_germ {W : Set ℂ} {r x : ℂ} {f g : ℂ → ℂ} (ho : IsOpen W) (hn : r ∉ W)
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticAt ℂ g r) (hx : g r = x)
    (he : f =ᶠ[𝓝[W] r] g) :
    ∃ F : ℂ → ℂ, F r = x ∧ EqOn F f W ∧ AnalyticOnNhd ℂ F (insert r W) := by
  -- BEGIN PROOF
  classical
  let F := W.piecewise f g
  have hF : EqOn F f W := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hG : g =ᶠ[𝓝 r] F := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
    by_cases hw : z ∈ W
    · exact (hz hw).symm.trans (hF hw).symm
    · exact (piecewise_eq_of_notMem _ _ _ hw).symm
  refine ⟨F, (piecewise_eq_of_notMem _ _ _ hn).trans hx, hF, ?_⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact hg.congr hG
  · exact (hf z hz).congr (Eventually.mono (ho.mem_nhds hz) fun w hw => (hF hw).symm)
  -- END PROOF

end LeanLibrary.SatelliteWakeMark
