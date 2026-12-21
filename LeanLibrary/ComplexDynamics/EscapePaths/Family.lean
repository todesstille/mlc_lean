module

public import LeanLibrary.ComplexDynamics.EscapePaths.Translations

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

/-- Only compactly contained points of D are used for composition.
The formula for the last image makes sense also when it lands on
the boundary. No convergence near that boundary is requested. -/
structure Family (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) : Prop where
  analytic : ∀ t : ℂ, ∀ z ∈ D,
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,z), AnalyticAt ℂ (G p.1) p.2
  limit : ∀ t : ℂ, ∀ z ∈ D,
    Tendsto (uncurry G) (atTop ×ˢ 𝓝 (t,z)) (𝓝 (turn t * F z))

def moved (G : ℕ → ℂ × ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0 => fun _ => turn
  | k+1 => fun n z => G n (z,moved G k n z)

theorem Family.marks (h : Family F D G) (hz : u ∈ phaseDomain F D k) :
    (∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 u, AnalyticAt ℂ (moved G k p.1) p.2) ∧
    Tendsto (uncurry (moved G k)) (atTop ×ˢ 𝓝 u) (𝓝 (phaseMark F k u)) := by
  induction k with
  | zero =>
    exact ⟨Eventually.of_forall fun p => turn_jet.1 p.2 (mem_univ _),
      (turn_deriv u).continuousAt.tendsto.comp tendsto_snd⟩
  | succ k ih =>
    have hu : phaseMark F k u ∈ D := hz k (Nat.lt_succ_self _)
    obtain ⟨ha,ht⟩ := ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))
    have hb := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ht)
    refine ⟨?_,(h.limit u _ hu).comp hb⟩
    filter_upwards [ha,hb.eventually (h.analytic u _ hu)] with p hp hh
    exact hh.comp (f := fun z => (z,moved G k p.1 z)) (analyticAt_id.prod hp)

theorem on_compact {A : Type} [TopologicalSpace A] {S : Set A} (hc : IsCompact S)
    {P : ℕ × A → Prop} (hp : ∀ z ∈ S, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 z, P p) :
    ∀ᶠ n in atTop, ∀ z ∈ S, P (n,z) := by
  have hh : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝ˢ S, P p :=
    hc.mem_prod_nhdsSet_of_forall hp
  obtain ⟨_,ha,_,hb,he⟩ := eventually_prod_iff.mp hh
  filter_upwards [ha] with n hn z hz using he hn (subset_of_mem_nhdsSet hb hz)

theorem Family.compact (h : Family F D G) (s : Sheet F D) (hc : IsCompact K)
    (hk : K ⊆ phaseDomain F D k) (he : 0 < ε) :
    ∀ᶠ n in atTop, AnalyticOnNhd ℂ (moved G k n) K ∧
      ∀ z ∈ K, ‖moved G k n z - phaseMark F k z‖ ≤ ε := by
  have hp (z : ℂ) (hz : z ∈ K) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 z, AnalyticAt ℂ (moved G k p.1) p.2 ∧
        ‖moved G k p.1 p.2 - phaseMark F k p.2‖ ≤ ε := by
    obtain ⟨ha,ht⟩ := h.marks (hk hz)
    have hd := (ht.sub ((s.phase_analytic k _ (hk hz)).continuousAt.tendsto.comp tendsto_snd)).norm
    rw [sub_self,norm_zero] at hd
    exact ha.and (hd.eventually (ge_mem_nhds he))
  filter_upwards [on_compact hc hp] with n hn using
    ⟨fun z hz => (hn z hz).1,fun z hz => (hn z hz).2⟩

end LeanLibrary.EscapePaths
