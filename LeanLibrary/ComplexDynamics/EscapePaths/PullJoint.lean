module

public import LeanLibrary.ComplexDynamics.EscapePaths.PullEstimate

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

structure Pulls (L : ℂ × ℂ → ℂ) (P : J → ℂ → ℂ) (b : J → ℂ)
    (V : Set ℂ) (r : ℝ) (T : J → ℂ → ℂ) : Prop where
  solves : ∀ t, Solves (fun z w => L (z,w) - P t z) (fun _ => b t) V r (T t)
  analytic : ∀ t, AnalyticOnNhd ℂ (T t) V

theorem PullWindow.pulls (h : PullWindow F D b L P V r δ) :
    ∃ T, Pulls L P b V r T := by
  choose T hs ha using h.solve
  exact ⟨T,hs,ha⟩

theorem Pulls.eqn (h : Pulls L P b V r T) (t : J) (hz : u ∈ V) :
    L (u,T t u) = P t u := sub_eq_zero.mp ((h.solves t).equation u hz)

theorem Pulls.bound (h : Pulls L P b V r T) (hw : PullWindow F D b L P V r δ)
    (t : J) (hz : u ∈ V) (hv : v ∈ closedBall (b t) r) :
    dist (T t u) v ≤ 2 * ‖L (u,v) - P t u‖ / δ := by
  have ha : AnalyticOnNhd ℂ (fun w => L (u,w) - P t u) (closedBall (b t) (2*r)) := by
    intro w h
    exact ((hw.analytic (u,w) ⟨hz,mem_iUnion.mpr ⟨t,h⟩⟩).comp
      (f := fun w => (u,w)) (analyticAt_const.prod analyticAt_id)).fun_sub analyticAt_const
  have hb : T t u ∈ closedBall (b t) r :=
    mem_closedBall.mpr (((h.solves t).distance _ hz).trans (half_le_self hw.win.pos.le))
  exact pull_residual hw.win (mem_range_self t) ha (hw.error t u hz)
    hb hv ((h.solves t).equation _ hz)

/-- Joint continuity is a consequence of the same inverse estimate
used for uniform convergence. The limiting path need not be smooth. -/
theorem Pulls.joint (h : Pulls L P b V r T) (hw : PullWindow F D b L P V r δ) :
    ContinuousOn (uncurry T) (univ ×ˢ V) := by
  rintro ⟨t,z⟩ ht
  let v := T t z
  have hv : dist v (b t) < r := ((h.solves t).distance z ht.2).trans_lt
    (half_lt_self hw.win.pos)
  have hc : v ∈ disks b r :=
    mem_iUnion.mpr ⟨t,mem_closedBall.mpr (by linarith [hw.win.pos])⟩
  have hh : ContinuousAt (fun p : J × ℂ => L (p.2,v)) (t,z) :=
    (hw.analytic (z,v) ⟨ht.2,hc⟩).continuousAt.comp (f := fun p : J × ℂ => (p.2,v))
      (continuous_snd.prodMk continuous_const).continuousAt
  have hlim : Tendsto (fun p : J × ℂ => 2 * ‖L (p.2,v) - P p.1 p.2‖ / δ)
      (𝓝[univ ×ˢ V] (t,z)) (𝓝 0) := by
    have hu := ((hh.continuousWithinAt.sub (hw.joint (t,z) ht)).norm.const_mul (2:ℝ)).div_const δ
    simpa [ContinuousWithinAt,v,uncurry,h.eqn t ht.2] using hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : ∀ᶠ p : J × ℂ in 𝓝 (t,z), dist v (b p.1) < r :=
    (continuous_const.dist (hw.path.comp continuous_fst)).continuousAt.eventually (gt_mem_nhds hv)
  filter_upwards [hlim.eventually (gt_mem_nhds hε),self_mem_nhdsWithin,
    hd.filter_mono nhdsWithin_le_nhds] with p hp hv' hb
  exact (h.bound hw p.1 hv'.2 (mem_closedBall.mpr hb.le)).trans_lt hp

end LeanLibrary.EscapePaths
