module

public import LeanLibrary.ComplexDynamics.LiftedFamily.Model

/-! Log-multiplier coordinates giving actual quadratic return multipliers. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftedFamily

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

def gamma (F : ℂ → ℂ → ℂ) (r : ℝ) (α : ℂ → ℂ) := α ∘ chi F r

theorem target_pos (hr : 0 < r) : 0 < targetR r := by
  unfold targetR scaleR
  positivity

theorem inverse_data (h : Branch b g r) :
    MapsTo g (ball 0 (targetR r)) (ball 0 r) ∧ InjOn g (ball 0 (targetR r)) ∧
    g 0 = 0 ∧ HasDerivAt g (-1) 0 := by
  have hp := h.pos
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) (targetR r) := mem_ball_self (target_pos hp)
  have he : g 0 = 0 := by simpa using h.small 0 h₀
  refine ⟨?_,fun _ hx _ hy he => (h.right hx).symm.trans ((congrArg b he).trans (h.right hy)),he,?_⟩
  · intro v hv
    have hh := mem_ball_zero_iff.mp hv
    unfold targetR scaleR at hh
    exact mem_ball_zero_iff.mpr (by linarith [h.small _ hv])
  have hd : deriv g 0 + 1 = 0 := by simpa using h.slope 0 h₀
  rw [← eq_neg_of_add_eq_zero_left hd]
  exact (h.analytic _ h₀).differentiableAt.hasDerivAt

structure LogDisk (P : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ P (ball 0 R)
  injective : InjOn P (ball 0 R)
  occurs : ∀ v ∈ ball (0:ℂ) R, v ≠ 0 → Occurs (param (P v)) (turn v)

theorem Model.inverse (d : Model F Ω r α) :
    Branch (betaFamily F) (chi F r) r := beta_inverse d.angles d.disk.holomorphic

theorem Model.log_disk (d : Model F Ω r α) :
    LogDisk (gamma F r α) (targetR r) := by
  have h := d.inverse
  obtain ⟨hm,hi,_,_⟩ := inverse_data h
  refine ⟨target_pos h.pos,d.analytic.comp h.analytic hm,d.injective.comp hi hm,?_⟩
  intro v hv hn
  have hu : ‖chi F r v‖ < 1/300 := by
    have ht := mem_ball_zero_iff.mp hv
    unfold targetR scaleR at ht
    linarith [h.small v hv,d.angles.small]
  have hne : chi F r v ≠ 0 := by
    intro he
    exact hn ((h.right hv).symm.trans ((congrArg (betaFamily F) he).trans
      (beta_data d.angles d.disk.holomorphic).2.1))
  simpa only [gamma,comp_apply,h.right hv] using d.second_occurs (hm hv) hu hne

theorem Model.jet (d : Model F Ω r α) :
    gamma F r α 0 = α 0 ∧ HasDerivAt (gamma F r α) (-deriv α 0) 0 := by
  obtain ⟨hm,_,hz,hd⟩ := inverse_data d.inverse
  have hh := ((d.analytic _ (hm (mem_ball_self (target_pos d.angles.pos)))).differentiableAt.hasDerivAt.comp 0 hd)
  rw [mul_neg_one,hz] at hh
  exact ⟨congrArg α hz,hh⟩

end LeanLibrary.LiftedFamily
