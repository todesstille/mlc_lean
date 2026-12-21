module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortAgreement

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

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}



structure EndClock (F : ℂ → ℂ) (U Z : ℂ → ℂ) (s : ℂ) (r : ℝ) (z : ℂ) : Prop where
  pos : 0 < r
  inside : MapsTo Z (high r) inlet
  value : ∀ t ∈ high r, target (s * Z t) = 1 + turn t
  final : z ∈ inlet
  tend : Tendsto Z atHeight (𝓝 z)
  analytic : AnalyticOnNhd ℂ (U ∘ Z) (high r)
  free : MapsTo (U ∘ Z) (high r) (post F)ᶜ
  regular : ∀ t ∈ high r, deriv (U ∘ Z) t ≠ 0

theorem Port.clock (h : Port F D Y U L s c A₀ X)
    (hm : MapsTo g (high 0) (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ high 0, X (g t) = 1 + turn t) :
    ∃ r Z a, EndClock F U Z s r a ∧ ∃ u ∈ high r, ∃ w ∈ outlet L,
      g u = target (s*w+c) ∧ ∃ k, History F D (Y w) ((U ∘ Z) u) k := by
  obtain ⟨ρ,_,_,A,hd⟩ := port_in (one_ne_zero : (1:ℂ) ≠ 0) univ_mem
  obtain ⟨r,hr,hb⟩ := late (one_plus_limit.eventually (ball_mem_nhds _ hd.pos)) 0
  obtain ⟨u,hu⟩ := inhabited_high r
  have hu' := high_mono hr.le hu
  have hh := h.read (hm hu') (by rw [he _ hu']; exact (one_plus_regular hu').1)
  rw [he _ hu'] at hh
  obtain ⟨w,hw,z,hz,k,hi,hk,hz'⟩ := hh
  obtain ⟨ha,hb',hc,hd'⟩ := hd.clocks h.sign (hb u hu) hz hz'
  let P := portLog s A (1+turn u) z
  let Z := fun t => P (1+turn t)
  have ht (t) (ht : t ∈ high r) : 1 + turn t ∈ ball 1 (2*ρ) :=
    ball_subset_ball (show ρ ≤ 2*ρ by linarith [hd.pos]) (hb t ht)
  have hv (t) (ht' : t ∈ high r) : target (s * Z t) = 1 + turn t := hd' _ (ht _ ht')
  have hm' : MapsTo Z (high r) inlet := fun t ht' => hb' (ht _ ht')
  have h₁ : AnalyticOnNhd ℂ (U ∘ Z) (high r) := h.charts.incoming.comp
    (fun t ht' => (ha _ (ht _ ht')).comp (f := fun t => 1 + turn t)
      (analyticAt_const.fun_add (turn_jet.1 _ (mem_univ _)))) hm'
  have hρ := mem_ball_self (x := (1:ℂ)) hd.local_log.pos
  refine ⟨r,Z,P 1,⟨hr,hm',hv,hb' hρ,(ha _ hρ).continuousAt.tendsto.comp one_plus_limit,
    h₁,?_,?_⟩,u,hu,w,hw,hi,k+1,hk.snoc (h.charts.right hz) ?_⟩
  · intro t ht'
    exact h.charts.forbidden (hm' ht') (unmarked_inlet h.sign
      (by rw [hv _ ht']; exact one_plus_regular (high_mono hr.le ht')))
  · intro t ht'
    obtain ⟨V,hV,hi'⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
      (turn_jet.1 t (mem_univ _))).mpr (turn_regular _)
    apply (exists_injOn_nhds_iff_deriv_ne_zero (h₁ t ht')).mp
    refine ⟨_,inter_mem hV ((high_open r).mem_nhds ht'),?_⟩
    intro x hx y hy he'
    apply hi' hx.1 hy.1
    apply add_left_cancel (a := (1:ℂ))
    rw [← hv _ hx.2,← hv _ hy.2,h.charts.inj (hm' hx.2) (hm' hy.2) he']
  rw [h.charts.end_eq _ hz,comp_apply,show Z u = z+1 from hc]

end LeanLibrary.EscapePaths
