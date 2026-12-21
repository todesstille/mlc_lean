module

public import LeanLibrary.ComplexDynamics.SideRectangles.Result

/-! Boundary oscillation inequalities and disjoint interior image disks on physical pieces. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSideBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

open LeanLibrary.PhysicalInversion

open LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion LeanLibrary.PeriodTiles
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.SheetRayFormula
variable {θ ω t s d l r : ℝ} {D : ℂ → ℂ}

open LeanLibrary.ExteriorPiece
variable {a₁ a₂ η : ℝ} {K : Set ℂ}

open LeanLibrary.SideRectangles

variable {T S : ℂ → ℂ}
variable {b₀ : Bool} {i : Family e p M V G}

/-- T is the boundary marking in physical exterior coordinates, S
the lifted map in model coordinates. A bound on distances in the
physical coordinate also controls variation for monotone side paths. -/
def Control (T S : ℂ → ℂ) (K : Set ℂ) (t d : ℝ) :=
  0 ≤ d ∧ ∀ {w z ζ ξ}, Boundary T K w ζ → Boundary T K z ξ →
    dist (S ζ) (S ξ) ≤ (d/t)*dist w z

def constant : ℝ := 1024*multiplierCost^2

theorem constant_pos : 0 < constant := by unfold constant multiplierCost;positivity

/-- All pieces are measured with one and the same map D into W.
Only this map needs to be injective across different pieces. -/
structure Supply (η : ℝ) (T S D : ℂ → ℂ) (W : Set ℂ) : Prop where
  bounded : Bornology.IsBounded W
  injective : InjOn D (strip η)
  into : MapsTo D (strip η) W
  local_bound : ∀ {x : ℂ} {t d l : ℝ}, Piece x t (rect x d l) →
    0 < d → 0 < l → d+l = 5*t/8 → rect x d l ⊆ strip η →
    ∃ (r : ℝ) (E : Set ℂ), Control T S (rect x d l) t r ∧
      r^2 ≤ constant*area E ∧ MeasurableSet E ∧ E ⊆ D '' rect x d l

theorem external_injective (hc : c ∈ mandelbrotSet) (hw : 0 < ω) (hh : ω ≤ 1/2) :
    InjOn (external c θ ω) (strip η) := by
  intro u hu v hv he
  have hp (w : ℂ) (h : w ∈ strip η) : 0 < (ExteriorPiece.normalize θ ω w).re := by
    rw [ExteriorPiece.re];exact mul_pos hw h.1
  obtain ⟨hr,ht⟩ := (point_equal (chosen_chart hc) (hp u hu) (hp v hv)).mp he
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp ht
  have hd : |(ExteriorPiece.normalize θ ω u).im - (ExteriorPiece.normalize θ ω v).im| < 1 := by
    simp only [ExteriorPiece.normalize,add_im,mul_im,ofReal_im,ofReal_re,I_re,I_im,zero_mul,add_zero,mul_one]
    rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_pos hw]
    apply lt_of_le_of_lt (mul_le_of_le_one_right hw.le (abs_le.mpr ⟨?_,?_⟩))
    · linarith
    · linarith [hu.2.2.1,hv.2.2.2.1]
    · linarith [hv.2.2.1,hu.2.2.2.1]
  rw [hk,abs_lt] at hd
  have h₀ : (-1:ℤ) < k := by exact_mod_cast hd.1
  have h₁ : k < (1:ℤ) := by exact_mod_cast hd.2
  rw [show k = 0 by omega,Int.cast_zero] at hk
  exact ExteriorPiece.injective θ hw (Complex.ext hr (sub_eq_zero.mp hk))

end LeanLibrary.PhysicalSideBounds
