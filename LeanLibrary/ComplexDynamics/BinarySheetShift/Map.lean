module

public import LeanLibrary.ComplexDynamics.HalfPlaneSheets.Result

/-! Reindex a full logarithmic sheet after one dynamical step. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BinarySheetShift



open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds LeanLibrary.SideRectangles
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

open LeanLibrary.DelayedRayTargets
variable {d : Family c p M V G}
local notation "H₊" => OrderedExteriorLift.half

open LeanLibrary.HalfPlaneSheets
open LeanLibrary.BinaryRayOrder
variable {e f : Family c p M V G} {b b' : Bool}

/-- The same linearizer and the same log of the multiplier are used
throughout this family of full logarithmic sheets. -/
structure Atlas (c : ℂ) (p : ℕ) (M : ℂ) (V G : ℂ → ℂ) where
  chart : ExteriorChart c G
  critical : c ∈ filled c
  positive : 0 < p
  origin : ℂ
  coord : ℂ → ℂ
  base : origin ∈ filled c
  linear : Linear ((quadraticMap c)^[p]) origin (Complex.exp M) coord V
  map : Family c p M V G → ℂ → ℂ
  full : ∀ d, Full d (map d)

def atlas (h : ExteriorChart c G) (hc : c ∈ filled c) (hu : u ∈ filled c)
    (hp : 0 < p) (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a) :
    Atlas c p M V G :=
  ⟨h,hc,hp,u,κ,hu,hm.symm ▸ hv,
    fun d => (HalfPlaneSheets.full h hc hu hv hm hp d).choose,
    fun d => (HalfPlaneSheets.full h hc hu hv hm hp d).choose_spec⟩

def halve (b : Bool) (x : ℂ) := (x+(digit b:ℂ)*I)/2

theorem halve_re (b : Bool) (z : ℂ) : (halve b z).re = z.re/2 := by
  simp [halve,div_ofNat_re]

theorem halve_im (b : Bool) (z : ℂ) : (halve b z).im = (z.im+digit b)/2 := by
  simp [halve,div_ofNat_im]

theorem halve_pos (hz : 0 < z.re) (b : Bool) : 0 < (halve b z).re := by
  rw [halve_re];positivity

theorem halve_slit (hz : z ∈ slit) (b : Bool) : halve b z ∈ slit := by
  refine ⟨halve_pos hz.1 _,?_⟩
  rw [halve_im]
  cases b <;> simp only [digit,Bool.false_eq_true,ite_true,ite_false] <;>
    constructor <;> linarith [hz.2.1,hz.2.2]

theorem half_forward (h : ExteriorChart c G) (hz : 0 < z.re) (b : Bool) :
    quadraticMap c (point G (halve b z)) = point G z := by
  have he := DelayedRayTargets.forward h hz 1 (if b then 1 else 0)
  cases b <;> simpa [DelayedRayTargets.retreat,halve,digit] using he

theorem half_opposite (h : ExteriorChart c G) (hz : 0 < z.re) :
    point G (halve true z) = -point G (halve false z) := by
  rw [show halve true z = halve false z + I/2 by simp [halve,digit];ring]
  exact ExteriorPolygon.opposite h (halve_pos hz _)

theorem half_choice (h : ExteriorChart c G) (hz : 0 < z.re) (hy : quadraticMap c y = point G z) :
    ∃ b, y = point G (halve b z) := by
  have he := hy.trans (half_forward h hz false).symm
  simp only [quadraticMap,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at he
  rcases he with he|he
  · exact ⟨false,he⟩
  · exact ⟨true,he.trans (half_opposite h hz).symm⟩

theorem distinct (h : ExteriorChart c G) (hz : z ∈ slit)
    (he : point G (halve b z) = point G (halve b' z)) : b = b' := by
  have hh := congrArg Complex.im (slit_injective h (halve_slit hz _) (halve_slit hz _) he)
  rw [halve_im,halve_im] at hh
  cases b <;> cases b' <;> simp [digit] at hh ⊢

end LeanLibrary.BinarySheetShift
