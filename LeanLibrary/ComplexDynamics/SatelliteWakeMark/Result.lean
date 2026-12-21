module

public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Simple
public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Paste
public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Outside
public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Period
public import LeanLibrary.ComplexDynamics.SatelliteWakeMark.Assemble

public section
noncomputable section

namespace LeanLibrary.SatelliteWakeMark

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters

theorem satellite_wake_branch {m p : ℕ} {a b : ℝ} {r x : ℂ}
    (h : Parabolic (m+1) r) (ht : UnitTime r x (m+1)) (hp : minimalPeriod (quadraticMap r) x = p)
    (hs : p < m+1) (hg : CharacteristicGap r (seriesAt r) x a b m) (hw : WakeData a b m r) :
    ∃ f, WakeBranch a b r x p f := by
  have hd := short_mark_simple h ht hp hs
  obtain ⟨g,hg'⟩ := fixed_mark (minimal_returns hp) hd
  obtain ⟨_,P,Z,hz,_⟩ := exact_at_gap h ht
  obtain ⟨hf,he⟩ := exact_on_open h ht hp hg hw
  have he' := boundary_continuation (wake_open hw) (joined_wake hw) hf
    (fun d h' => minimal_returns (he d h').1) (fun d h' => (he d h').2) hg'
    (real_parameter_limit hz.param hz.base) (real_parameter_limit hz.mark hz.start)
    (path_identification hg hw hz)
  obtain ⟨F,hx,hl,ha⟩ := paste_boundary_germ (wake_open hw) (root_not_open hw) hf
    hg'.analytic hg'.center he'
  exact ⟨F,branch_of_extension hp hd hx hl ha he⟩

end LeanLibrary.SatelliteWakeMark
