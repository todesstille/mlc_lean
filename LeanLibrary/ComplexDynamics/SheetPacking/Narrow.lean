module

public import LeanLibrary.ComplexDynamics.PanelSummation.Result

/-! Packing over compact substrips of the full coordinate half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetPacking






open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.StabilizedBranches
open LeanLibrary.ExteriorSheets LeanLibrary.SheetGerms LeanLibrary.BinarySheetShift
open LeanLibrary.OrderedExteriorLift LeanLibrary.HalfPlaneSheets
variable {e M x y w z : ℂ} {p m n : ℕ} {V : ℂ → ℂ} {K : Set ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e))

/-- Height ratios strictly below two, and angular spread below one turn. -/
structure Narrow (K : Set ℂ) : Prop where
  inside : K ⊆ half
  height : ∀ x ∈ K, ∀ y ∈ K, y.re < 2*x.re
  spread : ∀ x ∈ K, ∀ y ∈ K, |y.im-x.im| < 1

def radius (x : ℂ) := min x.re 1 / 8

theorem positive (hx : x ∈ half) : 0 < radius x := by
  change 0 < x.re at hx
  unfold radius
  positivity

theorem narrow_ball (hx : x ∈ half) : Narrow (closedBall x (radius x)) := by
  have ha : radius x ≤ x.re/8 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hb : radius x ≤ 1/8 := div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
  have hh (u : ℂ) (hu : u ∈ closedBall x (radius x)) :
      |u.re-x.re| ≤ radius x ∧ |u.im-x.im| ≤ radius x := by
    have hu' := mem_closedBall.mp hu
    rw [dist_eq_norm] at hu'
    exact ⟨(abs_re_le_norm (u-x)).trans hu',(abs_im_le_norm (u-x)).trans hu'⟩
  change 0 < x.re at hx
  constructor
  · intro y hy
    change 0 < y.re
    linarith [(abs_le.mp (hh y hy).1).1]
  · intro u hu v hv
    linarith [(abs_le.mp (hh u hu).1).1,(abs_le.mp (hh v hv).1).2]
  · intro u hu v hv
    rw [abs_lt]
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp (hh u hu).2
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp (hh v hv).2
    constructor <;> linarith

include A in
theorem no_later (h : Narrow K) (hx : x ∈ K) (hy : y ∈ K)
    (hu : (quadraticMap e)^[m] z = point (seriesAt e) x)
    (hv : (quadraticMap e)^[n] z = point (seriesAt e) y) : n ≤ m := by
  by_contra! hmn
  obtain ⟨j,hj,hp⟩ : ∃ j, n = j+m ∧ 1 ≤ j := ⟨n-m,by omega,by omega⟩
  rw [hj,iterate_add_apply,hu,ExteriorPolygon.iterate A.chart (h.inside hx)] at hv
  have hh : 0 < x.re := h.inside hx
  have ht := (point_equal A.chart
    (by rw [SquaringPolygon.advance_re];positivity) (h.inside hy)).mp hv
  have he := ht.1
  rw [SquaringPolygon.advance_re] at he
  have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  rw [pow_one] at hl
  exact (h.height _ hx _ hy).not_ge (he ▸ mul_le_mul_of_nonneg_right hl hh.le)

include A in
theorem unique (h : Narrow K) (hx : x ∈ K) (hy : y ∈ K)
    (hu : (quadraticMap e)^[m] z = point (seriesAt e) x)
    (hv : (quadraticMap e)^[n] z = point (seriesAt e) y) : m = n ∧ x = y := by
  have he := le_antisymm (no_later A h hy hx hv hu) (no_later A h hx hy hu hv)
  subst n
  obtain ⟨hr,ht⟩ := (point_equal A.chart (h.inside hx) (h.inside hy)).mp (hu.symm.trans hv)
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp ht
  have hl := h.spread y hy x hx
  rw [hk,abs_lt] at hl
  have h₀ : (-1:ℤ) < k := by exact_mod_cast hl.1
  have h₁ : k < (1:ℤ) := by exact_mod_cast hl.2
  rw [show k = 0 by omega,Int.cast_zero] at hk
  exact ⟨rfl,Complex.ext hr (sub_eq_zero.mp hk)⟩

end LeanLibrary.SheetPacking
