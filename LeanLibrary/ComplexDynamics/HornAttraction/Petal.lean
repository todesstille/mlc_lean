module

public import LeanLibrary.ComplexDynamics.HornAttraction.Wall

/-! HornAttraction — Petal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAttraction

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.QuadraticContact

def rightOf (R : ℝ) := {w : ℂ | R < w.re}

structure Petal (ν : ℕ) (u : ℂ) where
  R : ℝ
  pos : 0 < R
  ε : ℝ
  exponent : 0 < ε
  i : ℂ → ℂ
  B : ℂ → ℂ
  Φ : ℂ → ℂ
  formula : i = fun W => u * exp (-(log W / (ν : ℂ)))
  analytic : AnalyticOnNhd ℂ i (rightOf R)
  size : ∀ W ∈ rightOf R, ‖i W‖ = ‖u‖ * ‖W‖ ^ (-ε)
  regular : ∀ W ∈ rightOf R, deriv i W ≠ 0
  small : ∀ W ∈ rightOf R, ‖i W‖ < 1
  nonzero : ∀ W ∈ rightOf R, i W ≠ 0
  diff : DifferentiableOn ℂ B (rightOf R)
  move : ∀ W ∈ rightOf R, W.re + 1/2 ≤ (B W).re
  intertwine : ∀ W ∈ rightOf R, i (B W) = full (i W)
  abel : Dynamics.IsAbelFatouCoordOn B Φ (rightOf R)
  near : ∀ W ∈ rightOf R, ‖deriv Φ W - 1‖ ≤ 1 / 2

theorem full_analytic : AnalyticOnNhd ℂ full (ball 0 1) :=
  fun _ hz => (projected_analytic _ (disk hz)).congr (agrees (disk hz)).symm

theorem order : ∃ ν : ℕ, Dynamics.HasParabolicPetalNumber full 0 ν := by
  have he := agrees (z := 0) (Or.inl rfl)
  exact petal_number ⟨full_analytic _ (mem_ball_self one_pos),full_zero,
    he.deriv_eq.trans multiplier.deriv⟩ (fun h => nontrivial (he.symm.trans h))

theorem petal_family {ν : ℕ} (ht : Dynamics.HasParabolicPetalNumber full 0 ν) :
    ∃ A : ℂ, ∃ U : Finset ℂ, U.card = ν ∧ ∀ u ∈ U, direction ν A u ∧ Nonempty (Petal ν u) := by
  obtain ⟨hn,g,hg,ha,he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp ht
  obtain ⟨U,hu,h⟩ := count_directions hn ha
  refine ⟨_,U,hu,fun u hz => ⟨h u hz,?_⟩⟩
  obtain ⟨hne,hp⟩ := h u hz
  obtain ⟨R,M,ε,i,B,Φ,hi,hr,hm,hε,hb,hai,hs,hd,hsm,hB,hstep,hq,hΦ,hΦ'⟩ :=
    germ_chart one_pos full_analytic ht hg rfl he hne hp
  have hi' : i = fun W => u * exp (-(log W / (ν : ℂ))) := by simpa using hi
  refine ⟨⟨R,hr,ε,hε,i,B,Φ,hi',fun W hw => hai W (hr.trans hw),
    fun W hw => by simpa using hs W (hr.trans hw),fun W hw => hd W (hr.trans hw),
    fun W hw => mem_ball_zero_iff.mp (hsm W hw),fun W _ => ?_,hB,?_,hq,hΦ,hΦ'⟩⟩
  · rw [hi']; exact mul_ne_zero hne (exp_ne_zero _)
  · intro W hw
    have hh := (hstep W hw).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (le_of_lt (show R < W.re from hw))
        (neg_nonpos.mpr hε.le)) hm).trans hb.le)
    have hc := (abs_le.mp ((abs_re_le_norm _).trans hh)).1
    simp only [sub_re, one_re] at hc
    linarith

end LeanLibrary.HornAttraction
