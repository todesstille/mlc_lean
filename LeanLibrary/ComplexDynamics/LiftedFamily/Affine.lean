module

public import LeanLibrary.ComplexDynamics.DigitReturn.Result
public import LeanLibrary.ComplexDynamics.CardioidPortrait.Result

/-! Affine identification of the initial quadratic and its marked physical returns. -/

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

def param (u : ℂ) := cardioidParam (turn u)

def scale (u : ℂ) := 27/16 * (turn u)^2

def affine (u z : ℂ) := scale u * z + turn u/2

theorem affine_deriv (u z : ℂ) : HasDerivAt (affine u) (scale u) z := by
  have hh := (((hasDerivAt_id' z).const_mul (scale u)).add_const (turn u/2))
  rw [mul_one] at hh
  exact hh

theorem affine_critical (u : ℂ) : affine u criticalValue = param u := by
  unfold affine scale criticalValue param cardioidParam
  ring

theorem affine_conjugacy (u : ℂ) :
    Semiconj (affine u) (twist Qzero (turn u)) (quadraticMap (param u)) := by
  intro z
  unfold affine scale quadraticMap twist Qzero param cardioidParam
  ring

theorem scale_ne (u : ℂ) : scale u ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (exp_ne_zero _))

theorem multiplier (hx : (twist Qzero (turn u))^[n] x = x) :
    (quadraticMap (param u))^[n] (affine u x) = affine u x ∧
    deriv ((quadraticMap (param u))^[n]) (affine u x) =
      deriv ((twist Qzero (turn u))^[n]) x := by
  have he := (affine_conjugacy u).iterate_right n
  refine ⟨(he x).symm.trans (congrArg _ hx),?_⟩
  have hq : Differentiable ℂ (quadraticMap (param u)) :=
    fun z => (analyticAt_quadraticMap _ z).differentiableAt
  have ht : Differentiable ℂ (twist Qzero (turn u)) := by
    unfold twist Qzero
    fun_prop
  have hd := congrArg (fun f : ℂ → ℂ => deriv f x)
    (show affine u ∘ (twist Qzero (turn u))^[n] =
      (quadraticMap (param u))^[n] ∘ affine u from funext he)
  rw [deriv_comp _ (affine_deriv _ _).differentiableAt (ht.iterate _ _),
    deriv_comp _ (hq.iterate _ _) (affine_deriv _ _).differentiableAt,
    (affine_deriv _ _).deriv,(affine_deriv _ _).deriv,mul_comm (scale u)] at hd
  exact mul_right_cancel₀ (scale_ne u) hd.symm

def Occurs (c w : ℂ) :=
  ∃ x n, 0 < n ∧ (quadraticMap c)^[n] x = x ∧ deriv ((quadraticMap c)^[n]) x = w

theorem quadratic_occurs {V : Set ℂ}
    (h : PeriodicLift.Returns (twist Qzero (turn u)) V x n) :
    Occurs (param u) (deriv ((twist Qzero (turn u))^[n]) x) :=
  ⟨affine u x,n,h.positive,multiplier h.closed⟩

end LeanLibrary.LiftedFamily
