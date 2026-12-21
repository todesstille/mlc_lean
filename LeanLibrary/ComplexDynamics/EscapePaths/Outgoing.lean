module

public import LeanLibrary.ComplexDynamics.EscapePaths.Tuning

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

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

/-- The outgoing path A in §6.1. Its dependence on perturbations is
required only near the selected integer a. The real path time is
independent of the complex parameter. -/
structure Outgoing (a : ℂ) (U : ℂ → ℂ) (b : J → ℂ)
    (C : ℕ → J → ℂ → ℂ) : Prop where
  cont : Continuous b
  shift : b 1 = b 0 + 1
  regular : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a, ∀ t, AnalyticAt ℂ (C p.1 t) p.2
  joint : ∃ ρ > 0, ∀ᶠ n in atTop, ContinuousOn (uncurry (C n)) (univ ×ˢ ball a ρ)
  limit : ∀ ε > 0, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a,
    ∀ t, ‖C p.1 t p.2 - U (b t)‖ ≤ ε

theorem tune_event {P : ℕ × ℂ → Prop} (hp : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a, P p)
    (hk : IsCompact K) : ∀ᶠ v : ℕ × ℕ in atTop, ∀ z ∈ K, P (v.1,tune a v.2 z) := by
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp hp
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hB
  rw [← prod_atTop_atTop_eq]
  filter_upwards [tendsto_fst.eventually hA, tendsto_snd.eventually
    (Metric.tendstoUniformlyOn_iff.mp (tune_limit a hk.isBounded) _ hε)] with v hn hm z hz
  exact h hn (he (mem_ball.mpr ((dist_comm _ _).trans_lt (hm z hz))))

theorem tune_control (a : ℂ) (hk : IsCompact K) :
    ∀ᶠ p : ℕ × ℕ in atTop, AnalyticOnNhd ℂ (tune a p.2) K ∧
      ∀ z ∈ K, ‖tune a p.2 z‖ ≤ ‖a‖+1 := by
  obtain ⟨R,hR⟩ := hk.isBounded.exists_norm_le
  rw [← prod_atTop_atTop_eq]
  filter_upwards [tendsto_snd.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (R+1)))] with p hp
  exact ⟨fun z hz => tune_analytic hp (hR z hz),fun z hz => (tune_large hp (hR z hz)).2.2⟩

def adjusted (C : ℕ → J → ℂ → ℂ) (a : ℂ) (n k : ℕ) (t : J) (z : ℂ) :=
  C n t (tune a k z)

theorem Outgoing.adjust (h : Outgoing a U b C) (hk : IsCompact K) (he : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop,
      (∀ t, AnalyticOnNhd ℂ (adjusted C a p.1 p.2 t) K) ∧
      ContinuousOn (uncurry (adjusted C a p.1 p.2)) (univ ×ˢ K) ∧
      ∀ t, ∀ z ∈ K, ‖adjusted C a p.1 p.2 t z - U (b t)‖ ≤ ε := by
  obtain ⟨ρ,hρ,hj⟩ := h.joint
  have hh : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a,
      ContinuousOn (uncurry (C p.1)) (univ ×ˢ ball a ρ) ∧ p.2 ∈ ball a ρ :=
    (tendsto_fst.eventually hj).and (tendsto_snd.eventually (ball_mem_nhds _ hρ))
  filter_upwards [tune_event h.regular hk,tune_control a hk,tune_event hh hk,
    tune_event (h.limit _ he) hk] with p ha hc hm hl
  refine ⟨fun t z hz => (ha z hz t).comp (hc.1 z hz),?_,fun t z hz => hl z hz t⟩
  intro z hz
  have ht : ContinuousOn (fun x : J × ℂ => (x.1,tune a p.2 x.2)) (univ ×ˢ K) :=
    continuousOn_fst.prodMk (hc.1.continuousOn.comp continuousOn_snd (fun _ hx => hx.2))
  exact ((hm z.2 hz.2).1.comp ht (fun x hx => ⟨mem_univ _,(hm _ hx.2).2⟩)) z hz

end LeanLibrary.EscapePaths
