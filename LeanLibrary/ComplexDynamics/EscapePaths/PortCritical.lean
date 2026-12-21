module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortAlign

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


/-- The inverse over a punctured disk has a limit in the central component.
Near its last unmarked parent value we use an ordinary, unramified disk.
The remaining suffix, which can pass through a critical point, is used
only in the forward direction. -/
theorem Port.critical_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (hd : Pullable F D) (hc : IsClosed (post F))
    (ho : IsOpen (filledDomain F D Y U L s c)) :
    CriticalEnd X (component (filledDomain F D Y U L s c)) := by
  let : (atHeight).NeBot := height_neBot
  intro g hg hm he
  obtain ⟨r,Z,A,z,v,n,hf,u,hu,w,hw,hi,k,hh⟩ := h.suffix_planar hs hd hm he
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hf.avoids)
  obtain ⟨R,hR,hr⟩ := late (hf.limit.eventually (ball_mem_nhds _ (half_pos hρ))) r
  have hsub := high_mono hR.le
  have hsub' := hsub.trans (high_mono hf.pos.le)
  obtain ⟨p,hp⟩ := inhabited_high R
  obtain ⟨b,hb,hb',j,hj⟩ := h.align hg.continuousOn hm he hf hu hw hi hh (hsub hp)
  have hk : closedBall v (ρ/2) ⊆ ball v ρ := closedBall_subset_ball (half_lt_self hρ)
  have ha := ball_subset_closedBall (hr p hp)
  obtain ⟨B,hB,hY,i,hB₀,hH⟩ := h.charts.develop (g := id) isOpen_ball (simply_disk _ hρ)
    (hk ha) analyticOnNhd_id (fun _ hx => hρ' hx) (by simp) hb hj
    (isCompact_closedBall _ _) hk
  let T (t : ℂ) := target (s * B t + c)
  have hT (t) (ht : t ∈ closedBall v (ρ/2)) : ContinuousAt T t :=
    target_cont.continuousAt.comp (f := fun t => s*B t+c)
      ((continuousAt_const.mul (hB t ht).continuousAt).add continuousAt_const)
  have h₀ (t) (ht : t ∈ high R) := ball_subset_closedBall (hr t ht)
  have ha' := h.agree (high_convex R).isPreconnected hp hsub'
    (hg.continuousOn.mono hsub') (hm.mono_left hsub') (fun _ ht => he _ (hsub' ht))
    (A := T ∘ A) (fun t ht =>
      ((hT _ (h₀ t ht)).comp (hf.hol t (hsub ht)).continuousAt).continuousWithinAt)
    (by dsimp [T]; rw [hB₀,signed_minus h.sign,hb'])
    (fun t ht => ⟨_,hY (h₀ _ ht),_,hf.inside (hsub ht),_,rfl,
      (hH _ (h₀ _ ht)).append (hf.suffix _ (hsub ht)),(hf.value _ (hsub ht)).symm⟩)
  have hv := mem_closedBall_self (x := v) (half_pos hρ).le
  have hl : Tendsto g atHeight (𝓝 (T v)) :=
    ((hT v hv).tendsto.comp hf.limit).congr' ((above R).mono fun _ hz => ha' hz)
  have hv' : T v ∈ filledDomain F D Y U L s c :=
    Or.inr ⟨target (s*z),_,hY hv,_,hf.final,_,rfl,(hH _ hv).append hf.last,rfl⟩
  obtain ⟨t,ht,ht'⟩ := ((above 0).and
    (hl.eventually (ho.connectedComponentIn.eventually_mem
      (mem_connectedComponentIn hv')))).exists
  refine ⟨_,?_,hl⟩
  unfold component
  rw [connectedComponentIn_eq (hm ht),← connectedComponentIn_eq ht']
  exact mem_connectedComponentIn hv'

theorem Port.critical (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (hd : DisksAt F D 1) (hc : IsClosed (post F))
    (ho : IsOpen (filledDomain F D Y U L s c)) :
    CriticalEnd X (component (filledDomain F D Y U L s c)) :=
  Port.critical_planar h hs.planar (hs.pullable hd) hc ho

end LeanLibrary.EscapePaths
