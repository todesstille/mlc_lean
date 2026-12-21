module

public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.SqrtDeriv
public import LeanLibrary.ComplexDynamics.NormalizedTransit.Result

/-! Algebraic description of the principal sheet of the cubic model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalInverse

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

/-- Translate the critical point to zero and the critical value to zero. -/
def ramified (u : ℂ) := u^2 * (1+u)

theorem translate_model (u : ℂ) : model (u+sourcePoint) = ramified u + criticalValue := by
  unfold model sourcePoint ramified criticalValue
  ring

def sheet := {u : ℂ | 0 < u.re ∧ u.im^2 < 2*u.re + 3*u.re^2}

theorem sheet_open : IsOpen sheet :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
    (isOpen_lt (show Continuous (fun z : ℂ => z.im^2) by fun_prop)
      (show Continuous (fun z : ℂ => 2*z.re+3*z.re^2) by fun_prop))

theorem parts (u : ℂ) :
    (ramified u).re = u.re^2*(1+u.re) - (1+3*u.re)*u.im^2 ∧
    (ramified u).im = u.im * (2*u.re+3*u.re^2-u.im^2) := by
  simp only [ramified,pow_two,mul_im,mul_re,add_re,add_im,one_re,one_im]
  constructor <;> ring

theorem sheet_slit : MapsTo ramified sheet slitPlane := by
  intro u hu
  obtain ⟨hl,hr⟩ := hu
  rw [mem_slitPlane_iff,(parts u).1,(parts u).2]
  by_cases h : u.im = 0
  · left
    rw [h];simp; positivity
  · exact Or.inr (mul_ne_zero h (sub_pos.mpr hr).ne')

theorem sheet_factor (hu : u ∈ sheet) (hv : v ∈ sheet)
    (he : ramified u = ramified v) : 0 ≤ u.im*v.im := by
  have hh := congrArg Complex.im he
  rw [(parts u).2,(parts v).2] at hh
  have hp := sub_pos.mpr hu.2
  have hq := sub_pos.mpr hv.2
  apply nonneg_of_mul_nonneg_left _ hp
  rw [mul_right_comm,hh,mul_right_comm]
  exact mul_nonneg (mul_self_nonneg _) hq.le

theorem sheet_injective : InjOn ramified sheet := by
  intro u hu v hv he
  have hh : (u-v)*(u+v+u^2+u*v+v^2) = 0 := by
    rw [show (u-v)*(u+v+u^2+u*v+v^2) = ramified u-ramified v by unfold ramified;ring,he,sub_self]
  rcases mul_eq_zero.mp hh with h|h
  · exact sub_eq_zero.mp h
  have him := congrArg Complex.im h
  simp only [add_im,pow_two,mul_im,zero_im] at him
  have hu' := hu.1
  have hv' := hv.1
  have hm := sheet_factor hu hv he
  have hs : u.im = 0 ∧ v.im = 0 := by
    have hh : u.im*(1+2*u.re+v.re) = -(v.im*(1+u.re+2*v.re)) := by linarith
    have hh' : (u.im*v.im)*(1+2*u.re+v.re)*(1+u.re+2*v.re) =
        -(v.im*(1+u.re+2*v.re))^2 := by rw [mul_right_comm u.im,hh];ring
    have hp : 0 ≤ (u.im*v.im)*(1+2*u.re+v.re)*(1+u.re+2*v.re) := by positivity
    rw [hh'] at hp
    have h0 : v.im*(1+u.re+2*v.re) = 0 := by nlinarith
    rw [h0,neg_zero] at hh
    exact ⟨(mul_eq_zero.mp hh).resolve_right (by positivity),
      (mul_eq_zero.mp h0).resolve_right (by positivity)⟩
  have hr := congrArg Complex.re h
  simp only [add_re,pow_two,mul_re,zero_re,hs.1,hs.2,mul_zero,sub_zero] at hr
  exfalso
  exact (ne_of_gt (by positivity : 0 < u.re + v.re + u.re*u.re +
    u.re*v.re + v.re*v.re)) hr

end LeanLibrary.CriticalInverse
