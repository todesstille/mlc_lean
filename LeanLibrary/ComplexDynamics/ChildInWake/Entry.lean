module

public import LeanLibrary.ComplexDynamics.ChildInWake.Defs

public section

namespace LeanLibrary.ChildInWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters
open LeanLibrary.SatelliteWakeMark
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicWake LeanLibrary.RadialBranch

theorem child_path {m : ℕ} {a b : ℝ} {r x : ℂ} (h : Parabolic (m+1) r) (ht : UnitTime r x (m+1))
    (hg : CharacteristicGap r (seriesAt r) x a b m) (hw : WakeData a b m r) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ P 0 = r ∧ EntersLocus (m+1) P ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ openWake a b r := by
  -- BEGIN PROOF
  obtain ⟨q, P, Z, hp⟩ := repelling_approach h ht
  exact ⟨P, hp.param, hp.base, hp.enters,
    (path_identification hg hw hp).mono (fun _ hz => hz.1)⟩
  -- END PROOF

end LeanLibrary.ChildInWake
