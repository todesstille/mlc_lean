module

public import LeanLibrary.ComplexDynamics.BranchTransport.Result

/-! Analytic variation of the maps from a change of source. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SourceMotion

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem open_range (h : Moves M id x) (hS : S ∈ 𝓝 x) :
    ∀ᶠ p in along x, p.2 ∈ M p.1 '' S := by
  obtain ⟨V,ho,hx,hf,ha,hu⟩ := h.domain
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hS (ho.mem_nhds hx))
  have hm : ∀ z ∈ closedBall x r, Moves M id z := by
    intro z hz
    exact of_domain ho (hb hz).2 hf ha hu
  have he := uniform (isCompact_closedBall _ _) hm (by positivity : 0 < r/4)
  have hi := inj_compact (isCompact_closedBall _ _) hm (injOn_id _) (by simp)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ ball x (r/2) := ball_mem_nhds _ (by positivity)
  filter_upwards [point_limit.eventually hh,index_limit.eventually ha,
    index_limit.eventually he,index_limit.eventually hi] with p hz hn ht hu
  refine image_mono (ball_subset_closedBall.trans (hb.trans inter_subset_left))
    (LeanLibrary.DeckTransit.covers (hn.mono (hb.trans inter_subset_right))
      (hu.mono ball_subset_closedBall) hr ?_ hz)
  intro z h'
  rw [add_sub_cancel]
  exact (ht z h').le

variable (b : Family f S y G M T)

include b in
theorem moving_domain (hx : x ∈ S) : ∀ᶠ p in along x, p.2 ∈ T p.1 := by
  filter_upwards [open_range (b.changes _ hx) (b.domain.mem_nhds hx)] with p hp
  obtain ⟨z,hz,he⟩ := hp
  rw [← he]
  exact (b.conjugate _ _ hz).1

include b in
theorem family_limit (hx : x ∈ S) : Joint G x (f x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := Metric.tendsto_nhds.mp (b.analytic _ hx).continuousAt.tendsto _ he
  filter_upwards [open_range (b.changes _ hx) (inter_mem (b.domain.mem_nhds hx) hh)] with p hp
  obtain ⟨z,hz,he⟩ := hp
  rw [← he,(b.conjugate _ _ hz.1).2]
  exact hz.2

include b in
theorem moving_map (hx : x ∈ S) : Moves G f x := by
  refine ⟨b.analytic _ hx,?_,(b.domain.eventually_mem hx).mono fun _ hz => family_limit b hz⟩
  have hm := b.changes _ hx
  have hd := hm.derivative.limit
  rw [deriv_id] at hd
  have he := hm.regular.and (Tendsto.eventually hd (eventually_ne_nhds one_ne_zero))
  obtain ⟨V,ho,hV,h⟩ := unpack (P := fun n z => AnalyticAt ℂ (M n) z ∧ deriv (M n) z ≠ 0) he
  filter_upwards [open_range hm (inter_mem (b.domain.mem_nhds hx) (ho.mem_nhds hV)),
    index_limit.eventually h] with p hp hn
  obtain ⟨z,⟨hz,hv⟩,he⟩ := hp
  rw [← he]
  obtain ⟨ha,hd'⟩ := hn z hv
  apply (analyticAt_comp_iff_of_deriv_ne_zero ha hd').mp
  exact (b.analytic _ hz).congr ((b.domain.eventually_mem hz).mono
    fun _ hu => (b.conjugate p.1 _ hu).2.symm)

include b in
theorem same_regular (hx : x ∈ S) (hd : deriv f x ≠ 0) {ι : Type*}
    {l : Filter ι} {n : ι → ℕ} {u v : ι → ℂ}
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 x)) :
    ∀ᶠ i in l, G (n i) (u i) = G (n i) (v i) → u i = v i := by
  obtain ⟨r,hr,h⟩ := (moving_map b hx).local_inj hd
  filter_upwards [hn.eventually h,hu.eventually (ball_mem_nhds x hr),
    hv.eventually (ball_mem_nhds x hr)] with i hi hu hv using hi hu hv

end LeanLibrary.SourceMotion
