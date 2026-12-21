module

public import LeanLibrary.ComplexDynamics.ExternalBand.Result

/-! Analytic external coordinates in the physical plane and on the horn cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProjectedBand

open Complex Function Set Filter Metric Topology

open LeanLibrary.ExternalBand LeanLibrary.PhysicalFlightMarks LeanLibrary.RootPetal
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledIteration LeanLibrary.HolomorphicCollar LeanLibrary.LiftedHorn

variable {c u v w z x : ℂ} {n l m q M : ℕ} {Y G : ℂ → ℂ → ℂ}
variable {C δ K h R D ρ t : ℝ} {S A : Set ℂ}

/-- Imaginary part measured in radians. A positive real argument is
exactly the usual height on the prescribed ray. -/
def arg (v z : ℂ) := v * Complex.exp (-(z.im:ℂ)*I)
def stripRay (v c z : ℂ) := upperRay c (arg v z) z.re

theorem unit (hv : ‖v‖ = 1) (z : ℂ) : ‖arg v z‖ = 1 := by
  simp [arg,hv,Complex.norm_exp]

theorem real_axis (v c : ℂ) (t : ℝ) :
    stripRay v c t = upperRay c v t := by simp [stripRay,arg]

theorem ray_input (v c z : ℂ) :
    rayInput c (arg v z) z.re = v*Complex.exp (-z)/(basinRadius c:ℂ) := by
  have he : -(z.im:ℂ)*I + ↑(-z.re) = -z := by
    push_cast
    rw [neg_mul,← neg_add,add_comm,Complex.re_add_im]
  rw [rayInput,radiusPoint,arg,mul_assoc,Complex.ofReal_exp,← Complex.exp_add,he]

theorem clock (hv : periodicDirection q v) (hz : potential c 0 < z.re) :
    (quadraticMap c)^[q] (stripRay v c z) = stripRay v c ((2:ℂ)^q*z) := by
  have hw : squareIter q (arg v z) = arg v ((2:ℂ)^q*z) := by
    have hu : v^((2:ℕ)^q) = v := hv.2
    rw [squareIter,arg,arg,mul_pow,hu,← Complex.exp_nat_mul,
      show (2:ℂ)^q = ↑((2:ℝ)^q) by simp,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    push_cast
    ring_nf
  unfold stripRay
  rw [upper_iterate (unit hv.1 _) hz,hw,
    show (2:ℂ)^q = ↑((2:ℝ)^q) by simp,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem ray_regular (hv : ‖v‖ = 1) (hz : potential c 0 < z.re) :
    ContinuousAt (uncurry (stripRay v)) (c,z) ∧
    AnalyticAt ℂ (stripRay v c) z ∧ AnalyticAt ℂ (fun a => stripRay v a z) c := by
  have hp := upper_input (unit hv z) hz
  have hc : Continuous (fun p : ℂ × ℂ => (p.1,rayInput p.1 (arg v p.2) p.2.re)) := by
    have hi : Continuous (fun p : ℂ × ℂ => potential p.1 0) :=
      continuous_green_pair.comp' (continuous_fst.prodMk continuous_const)
    apply Continuous.prodMk continuous_fst
    simp only [ray_input,basinRadius]
    apply Continuous.div
    · fun_prop
    · fun_prop
    intro p
    exact ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have ha : AnalyticAt ℂ (fun w : ℂ => rayInput c (arg v w) w.re) z := by
    simp only [ray_input]
    fun_prop
  exact ⟨(basin_joint (p := (c,_)) hp).comp (x := (c,z))
      (f := fun p : ℂ × ℂ => (p.1,rayInput p.1 (arg v p.2) p.2.re)) hc.continuousAt,
    ((high_analytic (basin_series c)) _ hp).comp (x := z)
      (f := fun w : ℂ => rayInput c (arg v w) w.re) ha,
    RightAccess.analytic_ray (unit hv _) hz⟩

end LeanLibrary.ProjectedBand
