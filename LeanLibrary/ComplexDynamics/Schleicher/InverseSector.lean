module

public import LeanLibrary.ComplexDynamics.Schleicher.DoublingTail

/-! Dynamics of an inverse branch of an arbitrary positive return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.SectorBiholomorphism LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExteriorLogarithm

variable {U V K : Set ℂ} {c z : ℂ} {G : ℂ → ℂ}

variable {p : ℕ}

private theorem inverse_iter (h : MapsTo G V V) (hr : RightInvOn G ((quadraticMap c)^[p]) V)
    (hy : z ∈ V) (n : ℕ) : (quadraticMap c)^[p*n] (G^[n] z) = z := by
  rw [iterate_mul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply' G,hr (h.iterate n hy),ih]

private theorem inverse_bound (h : MapsTo G V V) (hr : RightInvOn G ((quadraticMap c)^[p]) V) :
    TauCeti.IsLocallyBoundedOn (fun n : ℕ => G^[n]) V := by
  apply TauCeti.isLocallyBoundedOn_def.mpr
  intro K hK hk
  obtain ⟨B,hB⟩ := hk.bddAbove_image
    (continuous_norm.continuousOn : ContinuousOn (norm : ℂ → ℝ) K)
  refine ⟨max B (‖c‖+2),?_⟩
  intro n z hz
  suffices hh : ∀ (m : ℕ) (x : ℂ), (quadraticMap c)^[m] x = z →
      ‖x‖ ≤ max B (‖c‖+2) from hh _ _ (inverse_iter h hr (hK hz) n)
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [show x = z from hx]
    exact (hB ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  | succ m ih =>
    intro x hx
    have hh := ih (quadraticMap c x) hx
    have hb : ‖x‖^2 ≤ ‖quadraticMap c x‖ + ‖c‖ := by
      rw [← norm_pow,show x ^ 2 = quadraticMap c x - c by simp [quadraticMap_def]]
      exact norm_sub_le _ _
    by_contra! hn
    have ha := (le_max_right B (‖c‖+2)).trans_lt hn
    nlinarith [hh.trans_lt hn,norm_nonneg c]

/-- Every subsequential analytic limit is constant. On the nonempty
exterior part, backward iteration divides the Green function by 2^p
at each step, so an open image would lie in the Julia set. -/
private theorem inverse_limit (hp : 0 < p) (h : MapsTo G V V) (hr : RightInvOn G ((quadraticMap c)^[p]) V)
    (ho : IsOpen V) (hc : IsPreconnected V) (he : (V \ filled c).Nonempty)
    (ha : DifferentiableOn ℂ G V) :
    ∃ (s : ℕ → ℕ) (w : ℂ) (F : ℂ → ℂ), StrictMono s ∧ ContinuousOn F V ∧
      (∀ y ∈ V, F y = w) ∧ TendstoLocallyUniformlyOn (fun n => G^[s n]) F atTop V := by
  obtain ⟨s,F,hs,hF,hl⟩ := TauCeti.montel ho (ha.iterate h) (inverse_bound h hr)
  rcases ((hF.analyticOnNhd ho).is_constant_or_isOpen hc) with ⟨w,hw⟩|hop
  · exact ⟨s,w,F,hs,hF.continuousOn,hw,hl⟩
  have hh (n : ℕ) (y : ℂ) (hy : y ∈ V) :
      potential c (G^[n] y) = potential c y / (2^p)^n := by
    rw [eq_div_iff (by positivity),mul_comm,← pow_mul,← quadratic_height,inverse_iter h hr hy]
  have hi : F '' (V \ filled c) ⊆ filled c := by
    rintro _ ⟨y,hy,rfl⟩
    apply potential_zero.mp
    have ht := ((continuous_potential c).tendsto _).comp (hl.tendsto_at hy.1)
    have hd := (tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne') |>.const_div_atTop (potential c y)).comp hs.tendsto_atTop
    exact tendsto_nhds_unique ht (hd.congr fun n => (hh _ _ hy.1).symm)
  obtain ⟨y,hy⟩ := he
  have hu := hop _ sdiff_subset (ho.sdiff (filled_compact c).isClosed)
  obtain ⟨n,hn⟩ := ((hl.tendsto_at hy.1).eventually
    (hu.mem_nhds (mem_image_of_mem F hy))).exists
  have hz : potential c (G^[s n] y) = 0 := potential_zero.mpr (hi hn)
  rw [hh _ y hy.1] at hz
  exact (hy.2 (potential_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by positivity)))).elim

/-- A single inverse branch on a connected domain meeting the basin
of infinity has at most one orbit trapped on a compact subset of its
domain. The branch itself need not have relatively compact image. -/
theorem return_trapping (hp : 0 < p) (hm : MapsTo G V V)
    (hr : RightInvOn G ((quadraticMap c)^[p]) V) (ha : DifferentiableOn ℂ G V)
    (hb : LeftInvOn G ((quadraticMap c)^[p]) U) (ho : IsOpen V)
    (hc : IsPreconnected V) (he : (V \ filled c).Nonempty) :
    ∃ w : ℂ, ∀ {K : Set ℂ}, IsCompact K → K ⊆ V → ∀ z : ℂ,
      (∀ j : ℕ, ((quadraticMap c)^[p])^[j] z ∈ K ∩ U) → z = w := by
  obtain ⟨s,w,F,hs',hF,hw,hl⟩ := inverse_limit hp hm hr ho hc he ha
  refine ⟨w,?_⟩
  intro K hk hi z hz
  obtain ⟨y,hy,t,ht,hlim⟩ := hk.tendsto_subseq
    (x := fun n => ((quadraticMap c)^[p])^[s n] z) (fun n => (hz _).1)
  have heq (n : ℕ) : G^[n] (((quadraticMap c)^[p])^[n] z) = z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply,iterate_succ_apply',hb (hz n).2,ih]
  have hlim' : Tendsto ((fun n => ((quadraticMap c)^[p])^[s n] z) ∘ t) atTop (𝓝[V] y) := by
    rw [nhdsWithin]
    exact tendsto_inf.mpr ⟨hlim,tendsto_principal.mpr
      (Eventually.of_forall fun n => hi (hz (s (t n))).1)⟩
  have hlt : TendstoLocallyUniformlyOn (fun n => G^[s (t n)]) F atTop V := by
    intro W hW x hx
    obtain ⟨A,hA,h⟩ := hl W hW x hx
    exact ⟨A,hA,ht.tendsto_atTop.eventually h⟩
  have hh := hlt.tendsto_comp (hF y (hi hy)) (hi hy) hlim'
  exact (tendsto_nhds_unique tendsto_const_nhds
    (hh.congr fun n => heq (s (t n)))).trans (hw _ (hi hy))


theorem inverse_trapping (hs : ConformalStep c U V) (hu : U ⊆ V)
    (hc : IsPreconnected V) (he : (V \ filled c).Nonempty) :
    ∃ w : ℂ, ∀ {K : Set ℂ}, IsCompact K → K ⊆ V → ∀ z : ℂ,
      (∀ j : ℕ, (quadraticMap c)^[j] z ∈ K ∩ U) → z = w := by
  let G := invFunOn (quadraticMap c) U
  have hm : MapsTo G V V := (hs.bijective.surjOn.mapsTo_invFunOn).mono_right hu
  exact return_trapping one_pos hm hs.bijective.invOn_invFunOn.2
    hs.inverse.differentiableOn hs.bijective.invOn_invFunOn.1 hs.target hc he

end LeanLibrary.Schleicher
