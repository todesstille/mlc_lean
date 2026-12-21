module

public import LeanLibrary.ComplexDynamics.EscapePaths.EndJoin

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {ρ : ℝ} {L : ℂ × ℂ → ℂ}

variable {d B x₀ : ℝ} {length : ℕ → ℝ} {leftEnd rightEnd : ℝ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

theorem approach_of_tracks (hs : Exterior F D S) (m : ℤ)
    (h : ∀ {Y X c τ}, Inverse F D Y → RightInverse F D Y X c τ → c ∉ D →
      ∀ᶠ j : ℤ in atTop, ∃ r ε length Z q C leftEnd rightEnd,
        EndPassage D G E p W X c m r ε j length Z q C ∧
        LongTrack m c length Z leftEnd rightEnd ∧
        (∀ x ≥ 0, leftEnd x ∈ S) ∧ (∀ x ≥ 0, rightEnd x ∈ S)) :
    Approach F D S G E p W m := by
  intro Y X c τ i x hc
  have ht : Tendsto (fun n : ℕ => (n:ℤ)-m) atTop atTop :=
    tendsto_atTop.2 fun k => by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℤ)).eventually
        (eventually_ge_atTop (k+m))] with n hn
      exact le_sub_iff_add_le.mpr hn
  filter_upwards [ht.eventually (h i x hc)] with n hn
  obtain ⟨_,_,_,Z,_,_,_,_,e,hl,h₁,h₂⟩ := hn
  have he : slice X p ((n:ℤ)-m) m = X (p+n) := by
    unfold slice
    congr 1
    push_cast
    ring
  rw [← he]
  exact ⟨fun n => Z n 0,e.start _ (mem_ball_self e.tube.pos),
    e.preimage _ (mem_ball_self e.tube.pos),e.join hs hc hl h₁ h₂⟩

theorem JoinedNear.change {x y x' y' : ℕ → ℂ → ℂ} (h : JoinedNear a E S u v x y)
    (hx : ∀ᶠ p in nearby a, x p.1 p.2 = x' p.1 p.2)
    (hy : ∀ᶠ p in nearby a, y p.1 p.2 = y' p.1 p.2) : JoinedNear a E S u v x' y' := by
  obtain ⟨q,C,hc,hs,h0,h1,he⟩ := h
  refine ⟨q,C,hc,hs,h0,h1,?_⟩
  filter_upwards [he,hx,hy] with p hp ha hb using
    ⟨hp.1.trans ha,hp.2.1.trans hb,hp.2.2⟩

def FirstAttachments (F : ℂ → ℂ) (D S : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (p : ℂ) (W : ℕ → J → ℂ → ℂ) (a : ℂ) : Prop :=
  ∀ v ∈ D, F v = p → ∀ x : ℕ → ℂ → ℂ, Tendsto (uncurry x) (nearby a) (𝓝 v) →
    (∀ᶠ u in nearby a, G u.1 (u.2,x u.1 u.2) = W u.1 0 u.2) →
    JoinedNear a E S v p x (tipOf W 0)

/-- Every specified first preimage, with its exact moving germ. -/
theorem BoundaryLoop.attachments (p : BoundaryLoop D b) (s : Sheet F D) (hs : Exterior F D S)
    (hc : IsPreconnected D) (h1 : (1:ℂ) ∈ D) (h : EndCharts F D)
    (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1) (ha : turn a = 1)
    (ht : Approach F D S G E (b 0) W a) :
    FirstAttachments F D S G E (target (b 0)) W a := by
  intro v hv he x hx hy
  obtain ⟨Y,X,c,r,i,hc',hX,hh⟩ := p.motion s hc h1 h hv he hg hr hw hm ha
  obtain ⟨n,⟨f,C,hf,h0,hend,hC,ho,_,hmatch⟩,y,hl,he',hy'⟩ :=
    (hh.and (ht i hX hc')).exists
  have hs' (t : J) : f t ∈ S := by
    apply hs.back _ (hf.inside t)
    rw [hf.value,repeatTarget,comp_apply,wind_target]
    exact hs.beyond (p.outside _)
  have he₀ := hC.attach (t := 0) (x := x) (by rwa [h0]) (by simpa using hy)
  have he₁ := hmatch y hl he'
  have hu : JoinedNear a E S v (X (b 0+n)) x y := by
    refine ⟨f,C,hC.path,hs',h0,hend,?_⟩
    filter_upwards [he₀,he₁,ho] with u hu hv hw using ⟨hu.symm,hv.symm,fun t => (hw t).2⟩
  exact hu.trans hy'

end LeanLibrary.EscapePaths
