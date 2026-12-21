module

public import LeanLibrary.ComplexDynamics.EscapePaths.SignedMotion

public import LeanLibrary.ComplexDynamics.EscapePaths.ConnectedCrossing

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


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}

variable {σ : J → J} {Tₙ : ℕ → ℂ × ℂ → ℂ} {E₁ : ℕ → ℂ → Set ℂ}


/-- The exit may occur at time zero. We retain this stronger condition
on the entire limiting path when passing to another dynamical level. -/
def transient (F : ℂ → ℂ) (D : Set ℂ) := {z | ∃ n : ℕ, F^[n] z ∉ D}

theorem transient_back (F : ℂ → ℂ) (D : Set ℂ) : Exterior F D (transient F D) := by
  refine ⟨fun _ h => ⟨0,h⟩,?_⟩
  rintro z _ ⟨n,hn⟩
  exact ⟨n+1,by rwa [iterate_succ_apply]⟩

theorem Exterior.contains_transient (h : Exterior F D S) : transient F D ⊆ S := by
  rintro z ⟨n,hn⟩
  induction n generalizing z with
  | zero => exact h.beyond hn
  | succ n ih =>
    by_cases hz : z ∈ D
    · exact h.back z hz (ih (by rwa [iterate_succ_apply] at hn))
    exact h.beyond hz

/-- Produce an external path entirely inside the chosen outgoing
sector. Its limiting points all leave the parent domain in finite
time. Its moving endpoints are a marked consecutive pair. -/
theorem InvariantArc.parent_path (h : InvariantArc F D q σ) (hi : Injective q)
    (s : Sheet F D) (hc : IsPreconnected D) (hd : Drift F A₀) (hn : deriv F 0 ≠ 0)
    (hf : EndCharts F D) (p : BoundaryLoop D b) (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ht : Approach F D (transient F D) G E (b 0) W 0)
    (hu : IsOpen V) (hU : AnalyticOnNhd ℂ U V) (hj : InjOn U V)
    (hv : OutSector F U V A₀) :
    ∃ f H l, Continuous f ∧ (∀ t, f t ∈ V ∧ U (f t) ∈ transient F D) ∧ f 1 = f 0 + 1 ∧
      NearPath 0 (U ∘ f) H ∧ ReturnTo 0 D G E H W l := by
  have h1 : (1:ℂ) ∈ D := h.stop ▸ h.inside 1
  have h₀ : turn 0 = 1 := turn_one_iff.mpr ⟨0,by norm_num⟩
  have hh := p.attachments s (transient_back F D) hc h1 hf hg hr hw hm h₀ ht
  obtain ⟨l,_,hZ,hp⟩ := (h.mark hi s hd hn (p.outside 0)).exists
  obtain ⟨ε,hε,he⟩ := hv
  obtain ⟨n,⟨f,H,hf',hH,hstart,hstop,hf₀⟩,he'⟩ :=
    ((hZ.deep_in s h.cut h.exterior (transient_back F D) h.exterior.contains_transient
      (hg.at_root h₀) hr p hw hm hh hp hd hε).and he).exists
  obtain ⟨l',hl',hm',hs',heq⟩ := PassageLimit.parametrize_of_inj hu hU hj hf'.cont
    (by rw [hstart,hstop,hZ.shift]) (fun t => he' _ (h.cut.complement
      (h.exterior.contains_transient (hf₀ t).1)).1 (hf₀ t).2)
  rw [← heq] at hf' hf₀
  exact ⟨l',H,l+n,hl',fun t => ⟨hm' t,(hf₀ t).1⟩,hs',hf',hH⟩

end LeanLibrary.EscapePaths
