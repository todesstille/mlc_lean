module

public import LeanLibrary.ComplexDynamics.InteriorDbar.Result
public import TauCeti.Analysis.Green.IndexOne

/-! Green's identity on holomorphic images of contours of index one. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.GreenTransport

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Green Bornology LeanLibrary.Beltrami
open scoped ComplexConjugate
variable {Ω : Opens ℂ} {F G l : ℂ → ℂ} {U K : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}

/-- The parameter interval may traverse non-simple closed contours.
Every bounded complementary component has positive winding one. -/
structure Positive (γ : ℝ → ℂ) (a b : ℝ) : Prop where
  lt : a < b
  ac : AbsolutelyContinuousOnInterval γ a b
  closed : γ a = γ b
  index : ∀ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
    Contour.windingNumber γ a b z = 1

def hull (γ : ℝ → ℂ) (a b : ℝ) := filledHull (γ '' uIcc a b)
def inside (γ : ℝ → ℂ) (a b : ℝ) := hull γ a b \ (γ '' uIcc a b)

theorem Positive.compact (h : Positive γ a b) : IsCompact (hull γ a b) := by
  have hc := isCompact_uIcc.image_of_continuousOn h.ac.continuousOn
  exact isCompact_iff_isClosed_bounded.mpr
    ⟨hc.isClosed.isClosed_filledHull,isBounded_filledHull.mpr hc.isBounded⟩

theorem Positive.open_inside (h : Positive γ a b) : IsOpen (inside γ a b) :=
  (isCompact_uIcc.image_of_continuousOn h.ac.continuousOn).isClosed.isOpen_filledHull_sdiff

theorem Positive.boundary (_h : Positive γ a b) :
    MapsTo γ (uIcc a b) (hull γ a b) :=
  (mapsTo_image γ _).mono_right subset_filledHull

def quarterTurn : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ I

theorem turn (z : ℂ) : quarterTurn z = I * z := rfl

theorem line (L : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    circulationFun (L ∘ F) (L ∘ quarterTurn ∘ F) γ t =
      L (F (γ t) * deriv γ t) := by
  have he (z w : ℂ) : z * w = w.re • z + w.im • (I*z) := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [real_smul,real_smul]
    ring
  simp only [circulationFun,comp_apply,turn]
  rw [he _ (deriv γ t),map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem area (L : ℂ →L[ℝ] ℝ) {z : ℂ} (h : DifferentiableAt ℝ F z) :
    curl (L ∘ F) (L ∘ quarterTurn ∘ F) z = L (2*I*conjWirtingerDeriv F z 1) := by
  rw [curl,(L.hasFDerivAt.comp z
    (quarterTurn.hasFDerivAt.comp z h.hasFDerivAt)).fderiv,
    (L.hasFDerivAt.comp z h.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply,turn,← map_sub,conjWirtingerDeriv_apply,
    smul_eq_mul,mul_one]
  congr 1
  linear_combination -(fderiv ℝ F z I) * Complex.I_sq

end LeanLibrary.GreenTransport
