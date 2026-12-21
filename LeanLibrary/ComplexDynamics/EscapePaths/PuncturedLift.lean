module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletLog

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


theorem Sheet.agree_on (h : Sheet F D) (hc : IsPreconnected K) (hu : u ∈ K)
    (hg : ContinuousOn g K) (ha : ContinuousOn A K) (hm : MapsTo g K D) (hn : MapsTo A K D)
    (hr : MapsTo (F ∘ g) K regular_values) (he : EqOn (F ∘ g) (F ∘ A) K)
    (hi : g u = A u) : EqOn g A K := by
  let _ := isPreconnected_iff_preconnectedSpace.mp hc
  have hh := h.agree_on_path (t₀ := (⟨u,hu⟩ : K)) (continuousOn_iff_continuous_domRestrict.mp hg)
    (continuousOn_iff_continuous_domRestrict.mp ha) (fun t => hm t.property)
    (fun t => hn t.property) (fun t => hr t.property) (fun _ => rfl)
    (fun t => (he t.property).symm) hi
  exact fun _ ht => congrFun hh ⟨_,ht⟩

theorem Sheet.boundary_at_origin (h : Sheet F D) (hd : deriv F 0 ≠ 0) :
    ∃ δ > 0, InjOn F (closedBall 0 δ) ∧ ∃ R ≥ 0,
      ∀ z ∈ sphere (0:ℂ) δ, ∀ t ∈ side (-1) R, F z ≠ target t := by
  obtain ⟨V,hV,hI⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
    (h.hol 0 h.inside)).mpr hd
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (h.op.mem_nhds h.inside))
  have hs := (closedBall_subset_ball (half_lt_self hδ)).trans hh
  have he := half_pos hδ
  have hi := hI.mono (hs.trans inter_subset_left)
  have hc : ContinuousOn (fun z => ‖F z‖) (sphere 0 (δ/2)) :=
    (h.hol.continuousOn.mono (sphere_subset_closedBall.trans (hs.trans inter_subset_right))).norm
  obtain ⟨a,ha,hm⟩ := (isCompact_sphere _ _).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr he.le) hc
  have hp : 0 < ‖F a‖ := norm_pos_iff.mpr (by
    intro hn
    have := hi (sphere_subset_closedBall ha) (mem_closedBall_self he.le) (hn.trans h.fixed.symm)
    exact he.ne (by rw [← mem_sphere.mp ha,this,dist_self]))
  obtain ⟨R,hR,hr⟩ := late (large_target.eventually
    (eventually_gt_atTop (‖F a‖⁻¹))) 0
  refine ⟨_,he,hi,R,hR.le,?_⟩
  intro z hz t ht ht'
  have ht'' : -t ∈ high R := by simpa [side,high] using ht
  have hl := hr _ ht''
  rw [target_norm,neg_im,mul_neg,Real.exp_neg] at hl
  have hu : ‖target t‖ < ‖F a‖ := by rw [target_norm]; exact (inv_lt_inv₀ hp (Real.exp_pos _)).mp hl
  exact (not_lt_of_ge (hm hz)) (by change ‖F z‖ < ‖F a‖; rwa [ht'])


theorem Sheet.punctured (h : Sheet F D) (hd : deriv F 0 ≠ 0) :
    ∃ δ > 0, InjOn F (closedBall 0 δ) ∧ ∃ R ≥ 0, ∀ u ∈ side (-1) R, ∀ v ∈ D,
      F v = target u → δ ≤ ‖v‖ → ∃ g, LogSheet F D g 1 (-1) R ∧ g u = v := by
  obtain ⟨δ,hδ,hi,R,hR,hb⟩ := h.boundary_at_origin hd
  refine ⟨δ,hδ,hi,R,hR,?_⟩
  intro u hu v hv he hn
  have hc := side_convex (-1) R
  have hs : IsSimplyConnected (side (-1) R) := by
    let _ := hc.contractibleSpace ⟨_,hu⟩
    exact inferInstanceAs (SimplyConnectedSpace (side (-1) R))
  have hr : MapsTo target (side (-1) R) regular_values :=
    fun z hz => by
      simpa using side_regular (s := 1) (Or.inl rfl) (Or.inr rfl) hR hz
  obtain ⟨g,hg,hgu,hm,hg'⟩ := h.regular_cover.lift (side_open _ _) hs hu
    (fun z _ => target_analytic z) hr hv he
  refine ⟨g,⟨Or.inr rfl,hR,hg,hm,fun z hz => by rw [one_mul,hg' z hz],δ,hδ,?_⟩,hgu⟩
  intro t ht
  by_contra! hlt
  obtain ⟨w,hw,hw'⟩ := hc.isPreconnected.intermediate_value ht hu hg.continuousOn.norm
    (show δ ∈ Icc ‖g t‖ ‖g u‖ from ⟨hlt.le,by rwa [hgu]⟩)
  exact hb _ (mem_sphere.mpr (by rw [dist_zero_right]; exact hw')) _ hw (hg' w hw)

end LeanLibrary.EscapePaths
