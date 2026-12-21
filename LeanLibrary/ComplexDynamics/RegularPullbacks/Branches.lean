module

public import LeanLibrary.ComplexDynamics.RegularPullbacks.Pointed

/-! RegularPullbacks — Branches. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RegularPullbacks

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

/-- The target may be a parametrized domain. Its points avoid all
critical values up to the depth of the specified pullback. -/
structure Target (c : ℂ) (U : Set ℂ) (Y : ℂ → ℂ) : Prop where
  domain : IsOpen U
  simple : IsSimplyConnected U
  analytic : AnalyticOnNhd ℂ Y U
  injective : InjOn Y U
  regular : ∀ z ∈ U, ∀ n : ℕ, Y z ≠ (quadraticMap c)^[n] c

structure Branch (c : ℂ) (U : Set ℂ) (Y : ℂ → ℂ) (m : ℕ) (B : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ B U
  equation : ∀ z ∈ U, (quadraticMap c)^[m] (B z) = Y z

theorem Branch.injective (h : Branch c U Y m B) (hy : InjOn Y U) : InjOn B U := by
  intro z hz w hw he
  apply hy hz hw
  rw [← h.equation z hz,he,h.equation w hw]

theorem Branch.free (h : Branch c U Y m B) (g : Target c U Y) (hz : z ∈ U) :
    B z ≠ c := by
  intro he
  exact g.regular z hz m ((h.equation z hz).symm.trans (congrArg _ he))

theorem Target.pullback (g : Target c U Y) (hx : x ∈ U) (hw : (quadraticMap c)^[m] w = Y x) :
    ∃ B, Branch c U Y m B ∧ B x = w := by
  induction m generalizing w with
  | zero => exact ⟨Y,⟨g.analytic,fun _ _ => rfl⟩,hw.symm⟩
  | succ m ih =>
    rw [iterate_succ_apply] at hw
    obtain ⟨B,hB,hx'⟩ := ih hw
    obtain ⟨D,hD,he,hr⟩ := pointed_root g.domain g.simple hB.analytic
      (fun _ hz => hB.free g hz) hx hx'.symm
    exact ⟨D,⟨hD,fun z hz => by rw [iterate_succ_apply,hr z hz,hB.equation z hz]⟩,he⟩

theorem Branch.shorter (h : Branch c U Y (m+n) B) :
    Branch c U Y m ((quadraticMap c)^[n] ∘ B) := by
  refine ⟨fun z hz => (((differentiable_quadraticMap c).iterate n).analyticAt _).comp
    (h.analytic z hz),fun z hz => ?_⟩
  rw [comp_apply,← iterate_add_apply,h.equation z hz]

end LeanLibrary.RegularPullbacks
