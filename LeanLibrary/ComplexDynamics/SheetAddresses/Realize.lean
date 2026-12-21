module

public import LeanLibrary.ComplexDynamics.SheetAddresses.Clock

/-! SheetAddresses — Realize. -/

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

variable (A : Atlas c p M V G)
include A

theorem expanding : 0 < M.re := by
  simpa [norm_exp,Real.one_lt_exp_iff] using A.linear.expands

/-- Uniform in the evaluation point, under a single real cutoff on
the logarithmic coordinate. No limiting choice of a new branch. -/
theorem cutoff : ∃ r : ℝ, ∀ (d : Family c p M V G) (l : ℕ) {z : ℂ}, 0 < z.re →
    (A.map d z - l*M).re < r →
    representative M V l (A.map d z) = point G (back (word A d (d.val.1+l*p)) z) := by
  obtain ⟨r,hr⟩ := finite_test A.linear rfl
  refine ⟨r,fun d l z hz hh => ?_⟩
  have he := (hr 0 0 _ _ (by simpa using hh)).mp (at_origin A d l rfl hz)
  simpa [representative] using he

theorem realized (d : Family c p M V G) (hz : 0 < z.re) :
    ∀ᶠ l : ℕ in atTop, representative M V l (A.map d z) =
      point G (back (word A d (d.val.1+l*p)) z) := by
  obtain ⟨r,hr⟩ := cutoff A
  filter_upwards [retreat_more (expanding A) (A.map d z) r] with l hl
  exact hr d l hz hl

theorem converges (d : Family c p M V G) (hz : 0 < z.re) :
    Tendsto (fun l : ℕ => point G (back (word A d (d.val.1+l*p)) z)) atTop (𝓝 A.origin) := by
  have hv := A.linear.regular.inverse.continuousAt
  rw [A.linear.origin] at hv
  have hh := hv.tendsto.comp (exp_left (expanding A) (A.map d z))
  rw [A.linear.center] at hh
  exact hh.congr' (realized A d hz)

end LeanLibrary.SheetAddresses
