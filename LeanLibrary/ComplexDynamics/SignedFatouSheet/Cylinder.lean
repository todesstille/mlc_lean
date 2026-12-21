module

public import LeanLibrary.ComplexDynamics.SignedFatouSheet.Sheet

/-! SignedFatouSheet — Cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedFatouSheet

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

def orient (a s : ℂ) := if 0 < a.re then s else -s

theorem orientation (a : ℂ) (hs : Sign s) : Sign (orient a s) := by
  rcases hs with rfl|rfl <;> unfold orient <;> split <;> norm_num [Sign]

theorem formula (a w : ℂ) (hs : Sign s) :
    project a s w = criticalValue * cylinder (orient a s) w := by
  have hk : conj kappa = -kappa := by simp [kappa,map_ofNat]
  have hr : conj s = s := by rcases hs with rfl|rfl <;> simp
  by_cases ha : 0 < a.re
  · simp only [project,orient,ite_eq_left ha]
  simp only [project,orient,ite_eq_right ha,map_mul,ReflectedLift.value_real,cylinder,
    CylinderProjection.factor,← Complex.exp_conj,map_neg,hk,hr,starRingEnd_self_apply]
  ring_nf

theorem analytic_project (a w : ℂ) (hs : Sign s) :
    AnalyticAt ℂ (project a s) w ∧ deriv (project a s) w ≠ 0 := by
  rw [show project a s = _ from funext (fun z => formula a z hs)]
  have hk := mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2)
    (neg_ne_zero.mpr (sign_ne (orientation a hs)))
  have hd := ((hasDerivAt_id' w).const_mul (-kappa * -orient a s)).cexp.const_mul criticalValue
  refine ⟨analyticAt_const.fun_mul analytic_cylinder,?_⟩
  rw [show deriv (fun z => criticalValue * cylinder (orient a s) z) w = _ from hd.deriv]
  exact mul_ne_zero (by norm_num [criticalValue]) (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero hk one_ne_zero))

theorem project_period (a w : ℂ) (hs : Sign s) (j : ℤ) :
    project a s (w+j) = project a s w := by
  rw [formula _ _ hs,formula _ _ hs,ModelCollar.integer_period (orientation a hs)]

theorem full_representative (a : ℂ) (hs : Sign s) (hz : z ≠ 0) :
    ∃ w : ℂ, 2 ≤ w.re ∧ w.re ≤ 3 ∧ project a s w = z := by
  obtain ⟨u,hu,he⟩ := ModelCollar.fundamental (orientation a hs) hz
  rw [CubicLog.mark_square (orientation a hs),← formula a u hs] at he
  refine ⟨u+(1:ℤ),?_,?_,(project_period _ _ hs 1).trans he⟩
  · simp only [add_re,one_re,Int.cast_one];linarith [hu.1]
  simp only [add_re,one_re,Int.cast_one];linarith [hu.2]

end LeanLibrary.SignedFatouSheet
