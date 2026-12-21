module

public import LeanLibrary.ComplexDynamics.LocalWake.Union
public import LeanLibrary.ComplexDynamics.LocalWake.Boundary
public import LeanLibrary.ComplexDynamics.LocalWake.Edge
public import LeanLibrary.ComplexDynamics.LocalWake.Inside
public import LeanLibrary.ComplexDynamics.LocalWake.Glue
public import LeanLibrary.ComplexDynamics.LocalWake.Radius

public section
noncomputable section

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

theorem local_side_connected {W : Set ℂ} {r : ℂ} (ho : IsOpen W) (hw : IsPreconnected W)
    (hf : ∀ R : ℝ, 0 < R → ∃ ε : ℝ, 0 < ε ∧ AgreesAway (frontier W) r R ε) :
    joinedNear Wᶜ r := by
  intro R hR
  obtain ⟨ε,he,hg⟩ := hf R hR
  obtain ⟨δ,hd,hdr,h1,h2⟩ := common_radius hR he
  refine ⟨δ/4,by positivity,?_⟩
  intro a ha b hb
  obtain ⟨ha',ha''⟩ := inside_cut_disk ha
  obtain ⟨hb',hb''⟩ := inside_cut_disk hb
  have hh := exterior_ratio_log ho hw ha' hb'
  have hl := piece_ratio_log ho hg hR (ball_subset_ball h1 ha'') (ball_subset_ball h1 hb'')
    (ball_subset_ball h2 ha'') (ball_subset_ball h2 hb'') hh
  have hi := cut_inclusion hd hdr Wᶜ r
  obtain ⟨hp,hq⟩ := piece_bounds ho.isClosed_compl (hi ha)
  exact joined_by_log (hi ha) (hi hb) hp hq (local_piece_edge ho (hi ha)) hl

theorem joined_wake {a b : ℝ} {m : ℕ} {r : ℂ} (h : WakeData a b m r) :
    joinedNear (openWake a b r)ᶜ r := by
  refine local_side_connected (wake_open h) isPreconnected_connectedComponentIn ?_
  intro R hR
  rw [boundary_agreement h]
  obtain ⟨δ,hd,hl⟩ := ray_log_agreement (direction_norm _) h.left hR
  obtain ⟨ε,he,hr⟩ := ray_log_agreement (direction_norm _) h.right hR
  exact ⟨_,lt_min hd he,agree_union hl hr⟩

end LeanLibrary.LocalWake
