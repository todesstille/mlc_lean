module

public import LeanLibrary.ComplexDynamics.SheetAddresses.Realize

/-! SheetAddresses — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetAddresses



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
open LeanLibrary.RayScalingEnds
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

open LeanLibrary.DelayedRayTargets
variable {d : Family c p M V G}
local notation "H₊" => OrderedExteriorLift.half

open LeanLibrary.HalfPlaneSheets
open LeanLibrary.BinaryRayOrder
variable {e f : Family c p M V G} {b b' : Bool}

open LeanLibrary.BinarySheetShift LeanLibrary.RescaledWindows

open LeanLibrary.SideRectangles
variable (A : Atlas c p M V G)

theorem constant_word (d : Family c p M V G) (b : Bool)
    (hh : ∀ n : ℕ, bit A ((up A)^[n] d) = b) (n : ℕ) :
    back (word A d n) (loc 1 (digit b)) = loc ((1/2:ℝ)^n) (digit b) := by
  induction n with
  | zero => rw [back_zero,pow_zero]
  | succ n ih =>
    rw [back_word,hh,ih,pow_succ]
    apply Complex.ext
    · rw [halve_re,loc_re,loc_re];ring
    · rw [halve_im,loc_im,loc_im];ring

theorem radial (hl : Lands G 1 β) (b : Bool) :
    Tendsto (fun n : ℕ => point G (loc ((1/2:ℝ)^n) (digit b))) atTop (𝓝 β) := by
  have hd : direction (digit b) = 1 := by
    cases b
    · simpa [digit] using RationalLanding.direction_integer 0
    · simpa [digit] using RationalLanding.direction_integer 1
  have ht : Tendsto (fun n : ℕ => 2*Real.pi*(1/2:ℝ)^n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*Real.pi)
    · exact show 0 < 2*Real.pi*(1/2:ℝ)^n by positivity
  exact (Tendsto.comp hl ht).congr (by intro n;simp [point_ray,loc_re,loc_im,hd])

/-- An orbit based away from the zero ray landing cannot grow a
constant backward tail, even after any number of previous steps. -/
theorem changes (hl : Lands G 1 β) (hne : A.origin ≠ β)
    (d : Family c p M V G) (b : Bool) :
    ∃ n : ℕ, bit A ((up A)^[n] d) ≠ b := by
  by_contra! hh
  have ht : Tendsto (fun l : ℕ => d.val.1+l*p) atTop atTop := by
    refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
    intro l
    exact (Nat.le_mul_of_pos_right _ A.positive).trans (Nat.le_add_left _ _)
  have he := converges A d (show 0 < (loc 1 (digit b)).re by rw [loc_re];norm_num)
  simp_rw [constant_word A d b hh] at he
  exact hne (tendsto_nhds_unique he ((radial hl b).comp ht))

end LeanLibrary.SheetAddresses
