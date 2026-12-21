module

public import LeanLibrary.ComplexDynamics.EscapePaths.EscapingParent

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
variable {s : ℂ} {B₁ : ℕ → ℂ → ℂ}


/-- Data at the outgoing end of a parent. The projected logarithm
has the form s w + B₁(n,t), where s is the sector sign. The parent
phase B(n,t) tends to zero locally uniformly in the new phase t. -/
structure MovingOutlet (U : ℂ → ℂ) (V : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E E₁ : ℕ → ℂ → Set ℂ) (Tₙ : ℕ → ℂ × ℂ → ℂ)
    (B B₁ : ℕ → ℂ → ℂ) (s c : ℂ) : Prop where
  sign : s = 1 ∨ s = -1
  parent : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 0)
  hol : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2
  offset : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c)
  shift : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B₁ p.1) p.2
  op : IsOpen V
  analytic : AnalyticOnNhd ℂ U V
  inj : InjOn U V
  chart : ∀ a, RootFamily a U V Tₙ
  abel : ∀ a, ∀ w ∈ V, w+1 ∈ V → ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
    Tₙ p.1 (p.2.1,p.2.2+1) = G p.1 (B p.1 p.2.1,Tₙ p.1 p.2)
  read : ∀ a, ∀ w ∈ V, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
    Tₙ p.1 p.2 ∈ E p.1 (B p.1 p.2.1) → target (s * p.2.2 + B₁ p.1 p.2.1) ∈ E₁ p.1 p.2.1

def resample (B : ℕ → ℂ → ℂ) (H : ℕ → J → ℂ → ℂ) :=
  fun n t => H n t ∘ B n

theorem MovingOutlet.up (h : MovingOutlet U V G E E₁ Tₙ B B₁ s c)
    (hf : Continuous f) (hm : ∀ t, f t ∈ V) (hs : f 1 = f 0 + 1)
    (hp : NearPath 0 (U ∘ f) H) (hr : ReturnTo 0 D G E H W l) :
    ∃ C, (∀ a, LocalLift a Tₙ f C (resample B H)) ∧
      (∀ a, ∀ᶠ p in nearby a, C p.1 1 p.2 = C p.1 0 p.2 + 1) ∧
      (∀ a, ∀ᶠ p in nearby a, ∀ t, target (s * C p.1 t p.2 + B₁ p.1 p.2) ∈ E₁ p.1 p.2) := by
  obtain ⟨C,hC⟩ := common_lift h.chart h.op h.analytic hf hm
    (fun t => (exists_injOn_nhds_iff_deriv_ne_zero (h.analytic _ (hm t))).mp
      ⟨V,h.op.mem_nhds (hm t),h.inj⟩)
    (W := resample B H) (fun a => hp.substitute (h.parent a) (h.hol a))
  have ht (a : ℂ) : Tendsto (fun p : ℕ × ℂ => (p.1,B p.1 p.2)) (nearby a) (nearby 0) :=
    tendsto_fst.prodMk (h.parent a)
  refine ⟨C,hC,?_,?_⟩
  · intro a
    apply (hC a).step hs
    have hu := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ((hC a).path.point 0))
    filter_upwards [hu.eventually (h.abel a _ (hm 0) (hs ▸ hm 1)),
      (ht a).eventually hr.step,(hC a).value] with p ha hstep hv
    change Tₙ p.1 (p.2,C p.1 0 p.2 + 1) = G p.1 (B p.1 p.2,Tₙ p.1 (p.2,C p.1 0 p.2)) at ha
    rw [ha,hv 0]
    exact hstep.symm
  intro a
  filter_upwards [(hC a).path.transfer (fun t => h.read a _ (hm t)),
    (ht a).eventually hr.out,(hC a).value] with p hh ho hv t
  apply hh t
  rw [hv t]
  exact (ho t).2

end LeanLibrary.EscapePaths
