module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortDisk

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


theorem simply_disk (v : ℂ) (hr : 0 < r) : IsSimplyConnected (ball v r) := by
  let _ := (convex_ball v r).contractibleSpace ⟨v,mem_ball_self hr⟩
  exact inferInstanceAs (SimplyConnectedSpace (ball v r))

theorem PassageCharts.lift_disk (h : PassageCharts F D Y U L A₀) (hs : s = 1 ∨ s = -1)
    (hd : PortDisk v A r) (hr : ball v (2*r) ⊆ regular_values)
    (hv : u ∈ ball v r) (hp : recorded F D Y U L s c p u) :
    ∃ B, AnalyticOnNhd ℂ B (ball v r) ∧ B u = p ∧
      ∀ x ∈ ball v r, recorded F D Y U L s c (B x) x := by
  obtain ⟨w,hw,z,hz,k,rfl,hk,he⟩ := hp
  obtain ⟨ha,hm,hb,hc⟩ := hd.clocks hs hv hz he
  let g := U ∘ portLog s A u z
  have hg : AnalyticOnNhd ℂ g (ball v (2*r)) := h.incoming.comp ha hm
  have h₀ : MapsTo g (ball v (2*r)) (post F)ᶜ := by
    intro x hx
    apply h.forbidden (hm hx)
    exact unmarked_inlet hs (by rw [hc _ hx]; exact hr hx)
  have hi : InjOn g (ball v (2*r)) := by
    intro x hx y hy he
    rw [← hc x hx,← hc y hy,h.inj (hm hx) (hm hy) he]
  have h₁ (x) (hx : x ∈ ball v (2*r)) : deriv g x ≠ 0 :=
    (exists_injOn_nhds_iff_deriv_ne_zero (hg _ hx)).mp
      ⟨_,isOpen_ball.mem_nhds hx,hi⟩
  have hh : History F D (Y w) (g u) (k+1) :=
    hk.snoc (h.right hz) (by rw [h.end_eq _ hz]; simp [g,hb])
  have hr' : r < 2*r := by linarith [hd.pos]
  obtain ⟨Z,hZ,hY,i,hZ₀,hH⟩ := h.develop isOpen_ball (simply_disk _ hd.local_log.pos)
    (ball_subset_ball hr'.le hv) hg h₀ h₁ hw hh (isCompact_closedBall v r)
    (closedBall_subset_ball hr')
  refine ⟨fun x => target (s * Z x + c),?_,by dsimp only; rw [hZ₀,signed_minus hs],?_⟩
  · intro x hx
    exact (target_analytic _).comp (f := fun x => s*Z x+c)
      ((analyticAt_const.fun_mul (hZ _ (ball_subset_closedBall hx))).fun_add analyticAt_const)
  intro x hx
  exact ⟨Z x,hY (ball_subset_closedBall hx),_,hm (ball_subset_ball hr'.le hx),
    _,rfl,hH x (ball_subset_closedBall hx),(hc x (ball_subset_ball hr'.le hx)).symm⟩

end LeanLibrary.EscapePaths
