module

public import LeanLibrary.ComplexDynamics.EscapePaths.Contact

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {γ : ℝ → ℂ} {b : ℝ} {x : ℕ → ℂ} {l : Filter ℝ}

variable [l.NeBot]

/-- At the first missing mark the path cannot leave a small circle:
the continuation would force a point on the circle to have its center value. -/
theorem Cluster.converges (a : Cluster F k γ b l x) (h : Flight F D k γ b p)
    (s : Sheet F D) (d : DisksAt F D 1) : Tendsto γ (𝓝[<] b) (𝓝 (x 0)) := by
  obtain ⟨j,hj,e,hj'⟩ := a.first h s
  have H : ∃ ρ > 0, ∀ S u, Tube F D k x ρ S u → ∀ v ∈ S,
      dist (mark F j v) (x j) ≤ 2 * dist (mark F j u) (x j) + dist (mark F k v) p := by
    rcases hj.eq_or_lt with rfl | hj
    · refine ⟨1,one_pos,fun _ _ _ _ _ => ?_⟩
      rw [a.last h]
      exact le_add_of_nonneg_left (by positivity)
    · obtain ⟨ρ,hρ,hh⟩ := a.collapse h s d hj (by rw [← hj']; exact e.exit)
      exact ⟨ρ,hρ,fun S u t v hv =>
        (hh S u t v hv).trans (le_add_of_nonneg_right dist_nonneg)⟩
  obtain ⟨ρ,hρ,hh⟩ := H
  obtain ⟨R,hR,hs⟩ := e.separation s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min R (min (ρ/2) ε)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < ρ :=
    (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self hρ)
  obtain ⟨η,hη,hb⟩ := hs r hr (min_le_left _ _)
  rw [hj'] at hb
  obtain ⟨q,hq,hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (h.active.and (h.last.eventually (ball_mem_nhds p (lt_min hρ (half_pos hη)))))
  have hx : ∀ᶠ t in l, ∀ i ∈ Iic k, dist (mark F i (γ t)) (x i) < ρ :=
    (eventually_all_finite (finite_Iic k)).mpr fun i hi =>
      Metric.tendsto_nhds.mp (a.conv i hi) ρ hρ
  have ht := (eventually_mem_set.mpr (Ioo_mem_nhdsLT hq)).filter_mono a.fine
  obtain ⟨t,ht',ht0,htj,htx⟩ := (ht.and ((Metric.tendsto_nhds.mp a.start r hr).and
    ((Metric.tendsto_nhds.mp (a.conv j hj) (η/4) (by positivity)).and hx))).exists
  have hc : ContinuousOn γ (Ioo q b) := fun _ h => (hI h).1.2.continuousWithinAt
  have hc' := ((convex_Ioo q b).isPathConnected (nonempty_Ioo.mpr hq)).image' hc
  suffices hh' : γ '' Ioo q b ⊆ ball (x 0) r by
    filter_upwards [Ioo_mem_nhdsLT hq] with z hz
    exact (mem_ball.mp (hh' (mem_image_of_mem _ hz))).trans_le
      (min_le_of_right_le (min_le_right _ _))
  by_contra hn
  obtain ⟨T,hT,hcT,huT,hrT,w,hw,he⟩ :=
    sphere_contact (a := x 0) (r := r) ht0 hc' (mem_image_of_mem _ ht') hn
  have hs' (z : ℂ) (hz : z ∈ T) :
      Active F D k z ∧ dist (mark F k z) p < min ρ (η/2) := by
    obtain ⟨y,hy,rfl⟩ := hT hz
    exact ⟨(hI hy).1.1,(hI hy).2⟩
  have htu : Tube F D k x ρ T (γ t) :=
    ⟨hcT,huT,fun z hz => (hs' z hz).1,hrT.trans (closedBall_subset_ball hr'),
      fun z hz => by rw [a.last h]; exact (lt_min_iff.mp (hs' z hz).2).1,htx⟩
  have hjv := hh T _ htu w hw
  change dist (mark F j (γ t)) (x j) < η/4 at htj
  linarith [hb w he,(lt_min_iff.mp (hs' w hw).2).2]

end LeanLibrary.EscapePaths
