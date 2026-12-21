module

public import LeanLibrary.ComplexDynamics.BinarySheetShift.Result

/-! Binary words and lifts with exact return counts. -/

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

/-- The order of these bits is the order in the inverse image,
so the next backward step prepends a digit. -/
def word (A : Atlas c p M V G) (d : Family c p M V G) : (n : ℕ) → Fin n → Bool
  | 0 => Fin.elim0
  | n+1 => Fin.cons (bit A ((up A)^[n] d)) (word A d n)

def back (w : Fin n → Bool) (z : ℂ) : ℂ := z/(2:ℂ)^n + (start w:ℂ)*I

theorem back_zero (w : Fin 0 → Bool) (z : ℂ) : back w z = z := by
  simp [back,start]

theorem back_cons (w : Fin n → Bool) (b : Bool) (z : ℂ) :
    back (n:=n+1) (Fin.cons b w) z = halve b (back w z) := by
  rw [back,back,start_cons,halve,pow_succ]
  push_cast
  ring

theorem back_pos (w : Fin n → Bool) (hz : 0 < z.re) : 0 < (back w z).re := by
  rw [back,← ofReal_ofNat (n:=2),← ofReal_pow,add_re,div_ofReal_re]
  simp only [mul_re,ofReal_im,I_re,zero_mul,mul_zero,sub_zero,add_zero]
  positivity

variable (A : Atlas c p M V G)

theorem back_word (d : Family c p M V G) (n : ℕ) (z : ℂ) :
    back (word A d (n+1)) z = halve (bit A ((up A)^[n] d)) (back (word A d n) z) :=
  back_cons ..

theorem back_initial (d : Family c p M V G) (n : ℕ) (z : ℂ) :
    back (word A d (n+1)) z = back (word A (up A d) n) (halve (bit A d) z) := by
  induction n with
  | zero => rw [back_word,iterate_zero_apply,back_zero,back_zero]
  | succ n ih =>
    rw [back_word,ih,back_word (d:=up A d),iterate_succ_apply]

end LeanLibrary.SheetAddresses
