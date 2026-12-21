module

public import LeanLibrary.ComplexDynamics.PrepetalShift.Result

/-! A selected inverse of a moving high iterate, Kapiamba 4.14. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SelectedInverse

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport LeanLibrary.MovingMark
open LeanLibrary.CriticalTransit
open Complex Function Set Filter Metric Topology

variable {F G X Y : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ}
variable {S K : Set ℂ} {r ε : ℝ} {D : ℕ → ℂ → Prop}

/-- The anchor depends on the argument. In particular a global univalence
assumption on the limiting high iterate is unnecessary. -/
def pick (F : ℕ → ℂ → ℂ) (u : ℂ → ℂ) (G : ℕ → ℂ → ℂ) (i : ℕ) (t : ℂ) :=
  first (F i) (u t) (G i t)

theorem disk (hf : Moves F f x) (hd : deriv f x ≠ 0) :
    ∃ r > 0, ∀ᶠ i in atTop, Disk (F i) x r := by
  obtain ⟨S,hS,hx,_,ha,_⟩ := hf.domain
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hx)
  obtain ⟨s,hs,hi⟩ := hf.local_inj hd
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [ha,hi] with i h h'
  exact ⟨lt_min hr hs,h.mono ((ball_subset_ball (min_le_left r s)).trans hb),
    h'.mono (ball_subset_ball (min_le_right r s))⟩

theorem hit (hf : Moves F f x) (hd : deriv f x ≠ 0) (hg : Joint G z (f x))
    (hr : 0 < r) (he : ∀ᶠ i in atTop, Disk (F i) x r) :
    ∀ᶠ p in along z, G p.1 p.2 ∈ F p.1 '' ball x r := by
  have hc : Tendsto (fun p : ℕ × ℂ => F p.1 x) (along z) (𝓝 (f x)) :=
    hf.limit.eval index_limit tendsto_const_nhds
  have ht : Tendsto (fun p : ℕ × ℂ => deriv (F p.1) x) (along z) (𝓝 (deriv f x)) :=
    hf.derivative.limit.eval index_limit tendsto_const_nhds
  have hs : Tendsto (fun p : ℕ × ℂ => ‖G p.1 p.2 - F p.1 x‖) (along z) (𝓝 0) := by
    simpa using (Tendsto.sub hg hc).norm
  have ha := (ht.norm.const_mul r).div_const 4
  have hh : 0 < r * ‖deriv f x‖ / 4 := by have := norm_pos_iff.mpr hd;positivity
  obtain ⟨c,hc',hc''⟩ := exists_between hh
  filter_upwards [index_limit.eventually he,hs.eventually (gt_mem_nhds hc'),
    ha.eventually (lt_mem_nhds hc'')] with p hp hv hw using disk_cover hp (hv.trans hw)

theorem chosen (hf : Moves F f (u z)) (hd : deriv f (u z) ≠ 0)
    (hu : ContinuousAt u z) (hg : Joint G z (f (u z))) (he : 0 < ε) :
    ∀ᶠ p in along z, F p.1 (pick F u G p.1 p.2) = G p.1 p.2 ∧
      dist (pick F u G p.1 p.2) (u z) < ε := by
  obtain ⟨r,hr,hb⟩ := disk hf hd
  let s := min (r/4) ε
  have hs : 0 < s := lt_min (by positivity) he
  have hr' : s ≤ r/4 := min_le_left _ _
  have hh : ∀ᶠ i in atTop, Disk (F i) (u z) s := by
    have h : ball (u z) s ⊆ ball (u z) r := ball_subset_ball (by linarith)
    exact hb.mono fun _ hi => ⟨hs,hi.analytic.mono h,hi.injective.mono h⟩
  filter_upwards [hit hf hd hg hs hh,index_limit.eventually hb,
    (hu.tendsto.comp point_limit).eventually (ball_mem_nhds _ hs)] with p hp ht hv
  obtain ⟨w,hw,hw'⟩ := hp
  rw [mem_ball] at hw
  have hw₁ : w ∈ ball (u z) r := mem_ball.mpr (by linarith)
  have heq : pick F u G p.1 p.2 = w := by
    apply first_eq hw'
    intro t h₁ h₂
    refine ht.injective ?_ hw₁ (h₁.trans hw'.symm)
    change dist t (u p.2) ≤ dist w (u p.2) at h₂
    change dist (u p.2) (u z) < s at hv
    rw [mem_ball]
    linarith [dist_triangle t (u p.2) (u z),dist_triangle_right w (u p.2) (u z)]
  rw [heq]
  exact ⟨hw',hw.trans_le (min_le_right _ _)⟩

end LeanLibrary.SelectedInverse
