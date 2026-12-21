module

public import LeanLibrary.ComplexDynamics.FullPlaneDomains.Rank
public import TauCeti.Analysis.Normed.Module.Connected
public import LeanLibrary.ComplexDynamics.ModelCollar.Result

/-! A continuous selection from finitely many holomorphic germs is holomorphic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticSelection

open TauCeti Complex Function Set Filter Metric Topology

variable {ι : Type*} [Finite ι] {z : ℂ} {f g : ℂ → ℂ}

private theorem avoid (hf : ContinuousAt f z) (hg : ContinuousAt g z) (h : f z ≠ g z) :
    ∀ᶠ x in 𝓝 z, f x ≠ g x :=
  ((hf.sub hg).eventually_ne (sub_ne_zero.mpr h)).mono fun _ he => sub_ne_zero.mp he

/-- Where distinct candidate values never collide, a continuous choice
agrees with one candidate on the whole connected set. -/
theorem one_choice {S : Set ℂ} (hS : IsConnected S) (F : ι → ℂ → ℂ)
    (hc : ∀ x ∈ S, ContinuousAt f x)
    (ha : ∀ x ∈ S, ∀ i, ContinuousAt (F i) x)
    (hp : ∀ x ∈ S, ∃ i, f x = F i x)
    (he : ∀ x ∈ S, ∀ i j, F i x = F j x → EqOn (F i) (F j) S) :
    ∃ i, EqOn f (F i) S := by
  obtain ⟨x,hx⟩ := hS.nonempty
  obtain ⟨i,hi⟩ := hp x hx
  refine ⟨i,fun y hy => ?_⟩
  suffices hh : f x = F i x ↔ f y = F i y from hh.mp hi
  refine hS.isPreconnected.induction₂ (fun u v => f u = F i u ↔ f v = F i v)
    ?_ (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
  intro u hu
  have hh : ∀ᶠ v in 𝓝 u, ∀ j, f v = F j v → f u = F j u := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : f u = F j u
    · exact Eventually.of_forall fun _ _ => h
    exact (avoid (hc _ hu) (ha _ hu j) h).mono fun _ h h' => (h h').elim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh] with v hv h
  refine ⟨fun h' => ?_,h i⟩
  obtain ⟨j,hj⟩ := hp _ hv
  exact hj.trans (he u hu j i ((h j hj).symm.trans h') hv)

theorem analytic (F : ι → ℂ → ℂ) (ha : ∀ i, AnalyticAt ℂ (F i) z)
    (hc : ∀ᶠ x in 𝓝 z, ContinuousAt f x)
    (hp : ∀ᶠ x in 𝓝 z, ∃ i, f x = F i x) : AnalyticAt ℂ f z := by
  have he : ∀ᶠ x in 𝓝[≠] z, ∀ i j, F i x = F j x ↔ F i =ᶠ[𝓝 z] F j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : F i =ᶠ[𝓝 z] F j
    · exact (eventually_nhdsWithin_of_eventually_nhds h).mono fun _ he => iff_of_true he h
    exact (((ha i).eventually_eq_or_eventually_ne (ha j)).resolve_left h).mono
      fun _ he => iff_of_false he h
  have ht : ∀ᶠ x in 𝓝 z, ∀ i, ContinuousAt (F i) x := eventually_all.mpr
    fun i => (ha i).eventually_analyticAt.mono fun _ h => h.continuousAt
  have hu : ∀ᶠ x in 𝓝 z, ∀ i, f x = F i x → f z = F i z := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : f z = F i z
    · exact Eventually.of_forall fun _ _ => h
    exact (avoid hc.self_of_nhds (ha i).continuousAt h).mono fun _ h h' => (h h').elim
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp
    (he.and (eventually_nhdsWithin_of_eventually_nhds (hc.and (ht.and (hp.and hu)))))
  let S := ball z r \ {z}
  have hs : IsConnected S := isConnected_ball_sdiff_singleton LeanLibrary.FullPlaneDomains.plane_rank z hr
  obtain ⟨i,hi⟩ := one_choice hs F (fun _ hx => (h hx).2.1) (fun _ hx => (h hx).2.2.1)
    (fun _ hx => (h hx).2.2.2.1) (fun _ hx i j hij _ hy =>
      ((h hy).1 i j).mpr (((h hx).1 i j).mp hij))
  apply (ha i).congr
  obtain ⟨u,hu'⟩ := hs.nonempty
  have hn := (h hu').2.2.2.2 i (hi hu')
  filter_upwards [ball_mem_nhds z hr] with v hv
  by_cases he' : v = z
  · rw [he',hn]
  exact (hi ⟨hv,he'⟩).symm

end LeanLibrary.AnalyticSelection
