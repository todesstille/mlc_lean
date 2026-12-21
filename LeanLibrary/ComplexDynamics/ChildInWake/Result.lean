module

public import LeanLibrary.ComplexDynamics.ChildInWake.Connected
public import LeanLibrary.ComplexDynamics.ChildInWake.Capture
public import LeanLibrary.ComplexDynamics.ChildInWake.Side
public import LeanLibrary.ComplexDynamics.ChildInWake.Closure
public import LeanLibrary.ComplexDynamics.ChildInWake.Rooted
public import LeanLibrary.ComplexDynamics.ChildInWake.Entry

public section
noncomputable section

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

theorem child_in_wake {m : ℕ} {a b : ℝ} {r x : ℂ} {H : Set ℂ} (h : IsRoot (m+1) H r)
    (ht : UnitTime r x (m+1)) (hg : CharacteristicGap r (seriesAt r) x a b m)
    (hw : WakeData a b m r) :
    H ⊆ openWake a b r ∧ closure H \ {r} ⊆ openWake a b r ∧ closure H ⊆ closedWake a b r := by
  obtain ⟨P,ha,he,hi,hp⟩ := child_path h.2.2 ht hg hw
  obtain ⟨S,hs,hS,hc⟩ := small_path_image ha he hi hp
  have hh := piece_in_child h hs (fun _ hz => (hS hz).1) hc
  obtain ⟨hc',hm,hn,hk⟩ := child_properties h
  obtain ⟨d,hd⟩ := hs.nonempty
  have hw' := connected_side (wake_open hw) (root_in_plane hw) hc' hm hn ⟨d,hh hd,(hS hd).2⟩
  exact ⟨hw',closed_side (wake_open hw) (root_in_plane hw) hk hw',
    fun _ hz => ⟨hk hz,closure_mono hw' hz⟩⟩

end LeanLibrary.ChildInWake
