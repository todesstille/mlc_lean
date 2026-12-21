module

public import LeanLibrary.ComplexDynamics.EscapePaths.Power

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

theorem Two.varies (ht : Two F a) (hr : 0 < r) :
    ∃ z ∈ ball a r, F z ≠ F a := by
  by_contra! h
  obtain ⟨U,hU,hh⟩ := ht
  obtain ⟨w,hw,hne⟩ :=
    ((((isOpen_ball.eventually_mem (mem_ball_self (x := a) hr)).and
      (eventually_mem_set.mpr hU)).filter_mono (nhdsWithin_le_nhds (s := ({a}ᶜ : Set ℂ)))).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨z,hz,hz'⟩ := ((isOpen_ball.eventually_mem (mem_ball_self (x := a) hr)).and
    ((eventually_mem_set.mpr hU).and (eventually_ne_nhds
      (show a ≠ w from Ne.symm hne))) |>.filter_mono
    (nhdsWithin_le_nhds (s := ({a}ᶜ : Set ℂ))) |>.and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have H := hh a (mem_of_mem_nhds hU) w hw.2 z hz.2.1 (h w hw.1).symm (h z hz.1).symm
  exact hz.2.2 (((H.resolve_left (Ne.symm hne)).resolve_left (Ne.symm hz')).symm)

theorem Power.retain (h : Power F D g) (hs : IsPreconnected S)
    (hf : MapsTo F S (ball 1 (1/4))) (hm : (S ∩ g '' ball 0 1).Nonempty) :
    S ⊆ g '' ball 0 1 := by
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hc := (isCompact_closedBall (0:ℂ) (1/2)).image_of_continuousOn
    (h.1.analytic.continuousOn.mono hsub)
  have hh (z : ℂ) (hz : z ∈ S) (hu : z ∈ g '' ball 0 1) :
      z ∈ g '' ball 0 (1/2) := by
    obtain ⟨w,hw,rfl⟩ := hu
    refine ⟨w,mem_ball_zero_iff.mpr ?_,rfl⟩
    have H := mem_ball.mp (hf hz)
    rcases h.2.2 _ hw with he|he <;> rw [he] at H <;> nlinarith
  obtain ⟨w,hw,hg⟩ := hm
  refine Subset.trans (hs.subset_left_of_subset_union (disk_open h.1 (by norm_num : (1:ℝ)/2 ≤ 1))
    hc.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
    ?_ ⟨w,hw,hh w hw hg⟩) (image_mono (ball_subset_ball (by norm_num)))
  intro z hz
  by_cases hu : z ∈ g '' closedBall 0 (1/2)
  · exact Or.inl (hh z hz (image_mono hsub hu))
  · exact Or.inr hu

theorem Sheet.critical_disks (s : Sheet F D) (hc : CriticalEnd F D) (ht : ∀ a ∈ D, Two F a) :
    DisksAt F D 1 := by
  refine ⟨1,one_pos,1,one_pos,?_⟩
  intro u hu hd
  suffices hh : ∃ G, Power F D G ∧ u ∈ G '' ball 0 1 by
    obtain ⟨G,hG,hx⟩ := hh
    exact ⟨G,hG.1,hG.2.1,hx,hG.2.2⟩
  by_cases hn : F u = 1
  · have H := (s.hol u hu).continuousAt
    rw [ContinuousAt,hn] at H
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp
      ((s.op.eventually_mem hu).and (H.eventually (ball_mem_nhds 1 (by norm_num : (0:ℝ)<1/4))))
    obtain ⟨w,hw,hn'⟩ := (ht u hu).varies hr
    obtain ⟨G,hG,hG'⟩ := s.power_regular hc ht (hb w hw).1
      (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) (hb w hw).2) (hn ▸ hn')
    exact ⟨G,hG,hG.retain (isPreconnected_ball (x := u) (r := r))
      (fun z hz => (hb z hz).2) ⟨w,hw,hG'⟩ (mem_ball_self hr)⟩
  exact s.power_regular hc ht hu hd hn

/-- The actual critical inverse disks for the full first horn. -/
theorem first_disks : DisksAt renorm firstDomain 1 :=
  first_sheet.critical_disks first_critical_end (fun _ hz => first_two hz)

end LeanLibrary.EscapePaths
