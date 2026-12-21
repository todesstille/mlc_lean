module

public import LeanLibrary.ComplexDynamics.EscapePaths.WingReading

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

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}

variable {Z₁ : ℂ → ℂ} {b₀ : ℂ} {σ : J → J}


/-- A common finite inverse chart at the parent boundary, with exact
integer alignment on the incoming quadrant. This handles both the
large and the small logarithmic ends. -/
theorem Port.wing_reading_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (hb : BranchEnds F D U)
    (hi : InvariantArc F D q σ)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r) :
    ∃ A B Z R v δ k m, WingReading F D Y U L s c η₀ g A B Z r R v δ k m := by
  obtain ⟨A,hA,m,hm⟩ := h.split_planar hs hg
  obtain ⟨B,T,v,hB⟩ := hb hA
  have hn : v ∈ (post F)ᶜ := fun hv => hB.outside (hi.post_subset hv)
  obtain ⟨ρ,hρ,hp⟩ := Metric.mem_nhds_iff.mp (hi.closed_post.isOpen_compl.mem_nhds hn)
  have hδ := half_pos hρ
  obtain ⟨R,hR,hr⟩ := wing_at hg.sign
    (hB.limit.eventually (ball_mem_nhds _ hδ)) T
  have he := hB.enlarge hR.le
  have hR' := hg.nonneg.trans he.later.le
  obtain ⟨u,hu,hu'⟩ := quadrant_point hg.sign hR'
  have hu₀ : u ∈ quadrant η₀ r := ⟨hu'.1,side_mono he.later.le hu'.2⟩
  have hv : u ∈ wing η₀ R := Or.inl hu
  have hm' : comesFrom F D Y L s c (g (u+m)) (B u) := by
    rw [he.agree ⟨hu₀,hv⟩]
    exact hm u hu₀
  obtain ⟨Z,k,hZ,hz⟩ := h.charts.section_disk h.sign
    (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hp)
    hδ (hr u hv) hm'
  refine ⟨A,B,Z,R,v,_,k,m,hA,he,hZ,fun _ ht => hr _ ht,?_⟩
  let K := quadrant η₀ r ∩ wing η₀ R
  let f := tipProjection Z s c ∘ B
  have hk : K ⊆ side η₀ r := fun _ hz => hz.1.2
  have ha : AnalyticOnNhd ℂ f K :=
    ((hZ.regular s c).comp he.hol (fun _ ht => hr _ ht)).mono inter_subset_right
  have ht := hg.translate h.sign m
  have hh : EqOn f (fun t => g (t+m)) K := by
    refine h.regular (P := fun t => target (s*t))
      (overlap_connected hg.sign hg.nonneg he.later.le) ⟨hu₀,hv⟩
      (fun _ hx => side_regular h.sign hg.sign hg.nonneg (hk hx))
      (ht.hol.continuousOn.mono hk) (ht.inside.mono_left hk)
      (fun _ hx => ht.right _ (hk hx)) ha.continuousOn hz.symm ?_
    intro z ht'
    exact hZ.record h.sign ht'.1.1 (hr _ ht'.2) (he.inside ht'.2) (he.value _ ht'.2)
  exact fun _ ht => (hh ht).symm

theorem Port.wing_reading (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (hd : deriv F 0 ≠ 0) (hl : SmallEnds F D)
    (hi : InvariantArc F D q σ) (hU : InletDecay U)
    (hg : LogSheet X (component (filledDomain F D Y U L s c)) g s η₀ r) :
    ∃ A B Z R v δ k m, WingReading F D Y U L s c η₀ g A B Z r R v δ k m :=
  Port.wing_reading_planar h hs.planar (h.charts.branch_ends hU hs hd hl) hi hg

end LeanLibrary.EscapePaths
