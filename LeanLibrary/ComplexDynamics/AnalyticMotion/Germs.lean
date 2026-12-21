module

public import LeanLibrary.ComplexDynamics.PerturbedAtlas.Result

/-! Local uniform analyticity on neighborhoods of a compact set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AnalyticMotion

open Complex Function Set Filter Metric Topology

variable {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

/-- Joint limit with the space variable allowed to move independently of the index. -/
def along (x : ℂ) : Filter (ℕ × ℂ) := atTop ×ˢ 𝓝 x

def Joint (F : ℕ → ℂ → ℂ) (x y : ℂ) : Prop :=
  Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (along x) (𝓝 y)

theorem index_limit : Tendsto Prod.fst (along x) atTop := tendsto_fst
theorem point_limit : Tendsto Prod.snd (along x) (𝓝 x) := tendsto_snd

theorem Joint.pair (h : Joint F x y) :
    Tendsto (fun p : ℕ × ℂ => (p.1,F p.1 p.2)) (along x) (along y) :=
  index_limit.prodMk h

theorem Joint.eval (h : Joint F x y) {ι : Type*} {l : Filter ι}
    {u : ι → ℕ} {v : ι → ℂ} (hu : Tendsto u l atTop) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => F (u i) (v i)) l (𝓝 y) := Tendsto.comp h (hu.prodMk hv)

theorem unpack (hp : ∀ᶠ q in along x, P q.1 q.2) :
    ∃ S : Set ℂ, IsOpen S ∧ x ∈ S ∧ ∀ᶠ n in atTop, ∀ z ∈ S, P n z := by
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp hp
  obtain ⟨S,hS,ho,hx⟩ := _root_.mem_nhds_iff.mp hB
  exact ⟨S,ho,hx,hA.mono fun _ ha _ hz => h ha (hS hz)⟩

theorem nearby (hp : ∀ᶠ q in along x, P q.1 q.2) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ q in along y, P q.1 q.2 := by
  obtain ⟨S,ho,hx,h⟩ := unpack hp
  filter_upwards [ho.eventually_mem hx] with y hy
  filter_upwards [index_limit.eventually h,point_limit.eventually (ho.eventually_mem hy)]
    with q hn hz using hn _ hz

theorem compact (hk : IsCompact K) (hp : ∀ x ∈ K, ∀ᶠ q in along x, P q.1 q.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  by_contra hn
  obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at h
  choose v hv hb using h
  obtain ⟨x,hx,t,ht,hv'⟩ := hk.tendsto_subseq hv
  have hh : Tendsto (fun j => (s (t j), v (t j))) atTop (along x) :=
    (hs.comp ht).tendsto_atTop.prodMk hv'
  obtain ⟨j,hj⟩ := (hh.eventually (hp x hx)).exists
  exact hb (t j) hj

structure Moves (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) : Prop where
  analytic : AnalyticAt ℂ f x
  regular : ∀ᶠ p in along x, AnalyticAt ℂ (F p.1) p.2
  limits : ∀ᶠ y in 𝓝 x, Joint F y (f y)

theorem Moves.limit (h : Moves F f x) : Joint F x (f x) := h.limits.self_of_nhds

theorem Moves.eventually (h : Moves F f x) : ∀ᶠ y in 𝓝 x, Moves F f y := by
  filter_upwards [h.analytic.eventually_analyticAt,nearby (P := fun n y => AnalyticAt ℂ (F n) y) h.regular,
    eventually_eventually_nhds.mpr h.limits] with y ha hr hl using ⟨ha,hr,hl⟩

theorem stationary (h : AnalyticAt ℂ f x) : Moves (fun _ => f) f x :=
  ⟨h,point_limit.eventually h.eventually_analyticAt,
    h.eventually_analyticAt.mono fun _ hy => hy.continuousAt.tendsto.comp point_limit⟩

theorem Moves.comp (hg : Moves G g (f x)) (hf : Moves F f x) :
    Moves (fun n => G n ∘ F n) (g ∘ f) x := by
  refine ⟨hg.analytic.comp hf.analytic,?_,?_⟩
  · filter_upwards [hf.regular,hf.limit.pair.eventually hg.regular] with p ha hb
    exact AnalyticAt.comp hb ha
  filter_upwards [hf.limits,hf.analytic.continuousAt.tendsto.eventually hg.limits] with y ha hb
  exact Tendsto.comp hb ha.pair

theorem Moves.congr (h : Moves F f x) (hG : ∀ᶠ p in along x, G p.1 p.2 = F p.1 p.2)
    (hg : g =ᶠ[𝓝 x] f) : Moves G g x := by
  obtain ⟨S,ho,hx,he⟩ := unpack (P := fun n z => G n z = F n z) hG
  refine ⟨h.analytic.congr hg.symm,?_,?_⟩
  · filter_upwards [h.regular,index_limit.eventually he,point_limit.eventually (ho.eventually_mem hx)]
      with p ha hn hz
    exact ha.congr ((ho.eventually_mem hz).mono fun _ hy => (hn _ hy).symm)
  filter_upwards [h.limits,hg,ho.eventually_mem hx] with y hy hgy hsy
  rw [hgy]
  apply Tendsto.congr' _ hy
  filter_upwards [index_limit.eventually he,point_limit.eventually (ho.eventually_mem hsy)]
    with p hn hz using (hn _ hz).symm

end LeanLibrary.AnalyticMotion
