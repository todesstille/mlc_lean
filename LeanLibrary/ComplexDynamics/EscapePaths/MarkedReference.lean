module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutgoingReference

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

/-- From a single inverse orbit retreating to zero, move the base to
any point of the cut complement. The number of initial steps is free. -/
theorem Backward.relocate (h : Backward F D ξ) (s : RegularCover F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (ha : Drift F A₀) (hl : Tendsto ξ atTop (𝓝 0))
    (hpath : JoinedIn Kᶜ (ξ 0) p) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z ∈ outgoingRegion A₀ R, History F D z p n := by
  obtain ⟨q,hq⟩ := hpath
  have hn (t) := (d.complement (hq t)).1
  obtain ⟨L,δ,hL⟩ := local_log (hn 0)
  obtain ⟨f,hf,_,he⟩ := phase_path q.continuous hn (a := -L (q 0))
    (hL.right _ (mem_closedBall_self hL.pos.le))
  let b := fun t => -f t
  have hb (t) : target (b t) = q t := by simp [b,target,he]
  have hm := d.log_path hf.neg rfl (fun t => by
    change target (b t) ∉ K
    rw [hb]
    exact hq t)
  have he₀ := (hb 0).trans q.source
  have he₁ := (hb 1).trans q.target
  obtain ⟨gₙ,hg,h₀,_⟩ := h.log_tower s d hs.back
    (by rw [hb]; exact hq 0) he₀
  have hh : Tendsto (fun n => gₙ n (b 0)) atTop (𝓝 0) :=
    hl.congr' (Eventually.of_forall fun n => (h₀ n).symm)
  have hd := hg.sector d ha (hm 0) hh (singleton_subset_iff.mpr (hm 1))
    isCompact_singleton (half_pos one_pos)
  have hhist : History F D (target (b 1)) p 0 :=
    ⟨fun i hi => by omega,he₁⟩
  filter_upwards [hd,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2*R))] with n hn hn'
  refine ⟨gₙ n (b 1),?_,by simpa only [b,Pi.neg_apply,zero_add] using hg.more (hm 1) hhist n⟩
  have hx := (abs_le.mp ((abs_re_le_norm _).trans (hn _ (mem_singleton (b 1))))).1
  rw [sub_re,natCast_re] at hx
  change R < (reverseTime A₀ (gₙ n (b 1))).re
  linarith

theorem Retreat.marked (h : Retreat F D K A₀ R g) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (ha : Drift F A₀) (hc : IsPathConnected Kᶜ) (hp : p ∉ K) :
    ∀ᶠ n : ℕ in atTop, ∃ Z, Reference F D K Z ∧ History F D (Z 0 0) p (n+1) := by
  obtain ⟨u,hu⟩ := (outgoing_path h.coeff h.pos).nonempty
  have hb : Backward F D (fun n => g^[n] u) := by
    refine ⟨fun n => h.within (h.maps.iterate _ hu),fun n => ?_⟩
    rw [iterate_succ_apply',h.right _ (h.maps.iterate n hu)]
  filter_upwards [hb.relocate s.regular_cover d hs ha (h.limit hu)
    (hc.joinedIn _ (h.clear hu) _ hp) R] with n hn
  obtain ⟨v,hv,hh⟩ := hn
  have he := h.right _ hv
  obtain ⟨Z,hZ,hz⟩ := h.reference (h.maps hv) (he.symm ▸ hv)
  refine ⟨Z,hZ,?_,?_⟩
  · intro i hi
    rw [hz]
    cases i with
    | zero => exact h.within (h.maps hv)
    | succ i =>
      rw [iterate_succ_apply,he]
      exact hh.inside i (by omega)
  rw [hz,iterate_succ_apply,he]; exact hh.value

end LeanLibrary.EscapePaths
