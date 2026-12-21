module

public import LeanLibrary.ComplexDynamics.VanishingCrosscut.Result

/-! Exact physical to model correspondence for the two kinds of sides. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PolygonCorrespondence

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
open LeanLibrary.CorrectedContours LeanLibrary.SideRectangles LeanLibrary.ExteriorPiece
open LeanLibrary.PhysicalSideBounds

variable {N k n j : ℕ} {a b d l x y R t η : ℝ} {D F T : ℂ → ℂ} {g : ℝ → ℝ}
variable {v u : ℂ} {γ φ : ℝ → ℂ} {K : Set ℂ} {b₀ : Bool}

def shoulderLevel (N : ℕ) := ((2:ℝ)^N)⁻¹
def heightLaw (N : ℕ) (x : ℝ) := (8*x)^N
def roofLaw (y : ℝ) := (y-1/8)/(3/4)
def shelfLaw (η y : ℝ) := η*((y-1/16)/(3/8))

theorem shoulder_pos (N : ℕ) : 0 < shoulderLevel N := by unfold shoulderLevel;positivity
theorem shoulder_small (hn : 2 ≤ N) : shoulderLevel N ≤ 1/4 := by
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  unfold shoulderLevel
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num at hh ⊢
  exact hh

def traceAt (T : ℂ → ℂ) (η : ℝ) (w ζ : ℂ) :=
  Tendsto T (𝓝[strip η] w) (𝓝 ζ)

/-- Boundary values approached through the physical escaping cell.
No condition on a limit at either vertex of height zero is imposed. -/
structure Mark (T : ℂ → ℂ) (N : ℕ) : Prop where
  outer : ∀ b : Bool, ∀ x ∈ Icc (1/16:ℝ) (1/8), traceAt T (shoulderLevel N)
    (loc (heightLaw N x) (edge b 0)) (loc x (edge b x))
  inner : ∀ b : Bool, ∀ x ∈ Ioc (0:ℝ) (1/16), traceAt T (shoulderLevel N)
    (loc (heightLaw N x) (edge b (shoulderLevel N))) (loc x (edge b (1/2-x)))
  roof : ∀ y ∈ Icc (1/8:ℝ) (7/8), traceAt T (shoulderLevel N)
    (loc 1 (roofLaw y)) (loc (1/8) y)
  shelf : ∀ b : Bool, ∀ y ∈ Icc (1/16:ℝ) (7/16), traceAt T (shoulderLevel N)
    (loc (shoulderLevel N) (edge b (shelfLaw (shoulderLevel N) y))) (loc (1/16) (edge b y))

theorem loc_eq (x y : ℝ) : loc x y = column x y := by
  exact (Complex.mk_eq_add_mul_I x y).symm

theorem height_dist (hy : x ≤ y) (a : ℝ) :
    dist (loc x a) (loc y a) = y-x := by
  rw [dist_comm,dist_eq_norm,loc,loc,add_sub_add_right_eq_sub,← ofReal_sub,
    norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy)]

theorem width_dist (hy : x ≤ y) (a : ℝ) :
    dist (loc a x) (loc a y) = y-x := by
  rw [dist_comm,dist_eq_norm,loc,loc,add_sub_add_left_eq_sub,← sub_mul,← ofReal_sub,
    norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy)]

theorem piece (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hu : ∀ x, HasDerivAt γ u x) (hc : Control T (F ∘ D) K t d)
    (ht : 0 < t) (hab : a ≤ b) (hs : K ⊆ strip η)
    (hp : ∀ x ∈ Icc a b, φ x ∈ closure K)
    (hm : ∀ x ∈ Icc a b, traceAt T η (φ x) (γ x))
    (hr : ∀ x ∈ Icc a b, γ x ∈ slit ∧ dist (D (γ x)) v ≤ R)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (φ x) (φ y) = g y-g x)
    (he : g b - g a = t) :
    ‖segment F D v γ u a b‖ ≤ d*R := by
  have hb (x) (hx : x ∈ Icc a b) : Boundary T K (φ x) (γ x) :=
    ⟨hp x hx,(hr x hx).1,(hm x hx).mono_left (nhdsWithin_mono _ hs)⟩
  have h := CorrectedContours.estimate (g:=fun x => d/t*g x) ha hf hu
    (fun x hx => (hr x hx).1) hab (fun x hx => (hr x hx).2) (by
      intro x hx y hy hxy
      simpa only [hd x hx y hy hxy,mul_sub] using hc.2 (hb x hx) (hb y hy))
  rw [← mul_sub,he,div_mul_cancel₀ _ ht.ne'] at h
  exact h

end LeanLibrary.PolygonCorrespondence
