module

public import LeanLibrary.ComplexDynamics.AnalyticMotion.Germs

/-! Differentiating a limit on a neighborhood that may depend on the center. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem joint_iff (ho : IsOpen S) (hc : ContinuousOn f S) :
    (∀ x ∈ S, Joint F x (f x)) ↔ TendstoLocallyUniformlyOn F f atTop S := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  constructor
  · intro h ε he x hx
    have hu := Metric.tendsto_nhds.mp (h x hx) (ε/2) (by positivity)
    have hv := Metric.tendsto_nhds.mp (hc.continuousAt (ho.mem_nhds hx)).tendsto
      (ε/2) (by positivity)
    obtain ⟨V,hV,hx',ht⟩ := unpack (P := fun n y => dist (F n y) (f x) < ε/2) hu
    refine ⟨V ∩ {y | dist (f y) (f x) < ε/2},mem_nhdsWithin_of_mem_nhds
      (inter_mem (hV.mem_nhds hx') hv),?_⟩
    filter_upwards [ht] with n hn y hy
    have h' : dist (f y) (f x) < ε/2 := hy.2
    linarith [dist_triangle_right (f y) (F n y) (f x),hn y hy.1]
  · intro h x hx
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨V,hV,ht⟩ := h (ε/2) (by positivity) x hx
    rw [ho.nhdsWithin_eq hx] at hV
    have hv := Metric.tendsto_nhds.mp (hc.continuousAt (ho.mem_nhds hx)).tendsto
      (ε/2) (by positivity)
    filter_upwards [index_limit.eventually ht,point_limit.eventually (show ∀ᶠ z in 𝓝 x, z ∈ V from hV),
      point_limit.eventually hv] with p hn hz hy
    change dist (f p.2) (f x) < ε/2 at hy
    linarith [dist_triangle_left (F p.1 p.2) (f x) (f p.2),hn p.2 hz]

theorem Moves.domain (h : Moves F f x) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ AnalyticOnNhd ℂ f V ∧
      (∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) V) ∧ TendstoLocallyUniformlyOn F f atTop V := by
  obtain ⟨S,hS,hx,ht⟩ := unpack (P := fun n z => AnalyticAt ℂ (F n) z) h.regular
  obtain ⟨T,hT,ho,hy⟩ := _root_.mem_nhds_iff.mp h.eventually
  have hc : AnalyticOnNhd ℂ f (S ∩ T) := fun _ hz => (show Moves F f _ from hT hz.2).analytic
  exact ⟨S ∩ T,hS.inter ho,⟨hx,hy⟩,hc,ht.mono (fun _ hn _ hz => hn _ hz.1),
    (joint_iff (hS.inter ho) hc.continuousOn).mp (fun _ hz => (show Moves F f _ from hT hz.2).limit)⟩

theorem of_domain (ho : IsOpen S) (hx : x ∈ S) (ha : AnalyticOnNhd ℂ f S)
    (ht : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) S)
    (h : TendstoLocallyUniformlyOn F f atTop S) : Moves F f x := by
  refine ⟨ha x hx,?_,(ho.eventually_mem hx).mono fun _ hz =>
    (joint_iff ho ha.continuousOn).mpr h _ hz⟩
  filter_upwards [index_limit.eventually ht,point_limit.eventually (ho.eventually_mem hx)]
    with p hn hz using hn _ hz

theorem Moves.derivative (h : Moves F f x) : Moves (deriv ∘ F) (deriv f) x := by
  obtain ⟨S,ho,hx,ha,ht,hu⟩ := h.domain
  exact of_domain ho hx ha.deriv (ht.mono (fun _ hn => hn.deriv))
    (hu.deriv (ht.mono (fun _ hn => hn.differentiableOn)) ho)

theorem Moves.close (h : Moves F f x) (he : 0 < ε) :
    ∀ᶠ p in along x, ‖F p.1 p.2 - f p.2‖ < ε := by
  have hc : Joint F x (f x) := h.limit
  have ht := (show Tendsto _ _ _ from hc).sub (h.analytic.continuousAt.tendsto.comp point_limit)
  rw [sub_self] at ht
  exact ht.norm.eventually (gt_mem_nhds (by simpa using he : ‖(0:ℂ)‖ < ε))

theorem uniform (hk : IsCompact K) (h : ∀ x ∈ K, Moves F f x) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ‖F n z - f z‖ < ε :=
  compact hk (P := fun n z => ‖F n z - f z‖ < ε) (fun _ hz => (h _ hz).close he)

end LeanLibrary.AnalyticMotion
