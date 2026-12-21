module

public import LeanLibrary.ComplexDynamics.SheetProfiles.View

/-! SheetProfiles — Decode. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetProfiles



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D W : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

open LeanLibrary.DeepRayWindows

open LeanLibrary.ClosedWindowDigits

open LeanLibrary.RescaledWindows LeanLibrary.BinarySheetShift LeanLibrary.SheetAddresses
open LeanLibrary.ExteriorSheets LeanLibrary.PeriodExtension LeanLibrary.HalfPlaneSheets
variable {p : ℕ} {M : ℂ} {V : ℂ → ℂ}
local notation "𝓐" => Atlas e p M V (seriesAt e)
local notation "𝓕" => Family e p M V (seriesAt e)

theorem decode (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) (q : ℤ)
    (w : Fin n → Bool) (s t : ℝ) :
    back w (profile L a b m q w s t) = value L a b m w s t - q*I := by
  rw [back,profile,mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  push_cast
  ring

theorem back_injective (w : Fin n → Bool) : Injective (back w) := by
  intro z u he
  exact (div_left_inj₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0))).mp (add_right_cancel he)

variable (A : Atlas e p M V (seriesAt e))

theorem angle_step (a b : ℝ) (m : ℕ) (d : 𝓕) (n : ℕ) (s : ℝ) :
    pullWord a b m (word A d (n+1)) s =
      pullWord a b m (word A (BinarySheetShift.up A d) n) (pullAngle a b m (bit A d) s) := by
  induction n with
  | zero => simp [word,pullWord]
  | succ n ih =>
    simp only [word,pullWord,Fin.cons_zero,Fin.cons_succ,iterate_succ_apply]
    simpa only [word,pullWord,Fin.cons_zero,Fin.cons_succ,iterate_succ_apply] using
      congrArg (pullAngle a b m (bit A ((BinarySheetShift.up A)^[n+1] d))) ih

theorem value_step (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) (d : 𝓕) (n : ℕ) (s t : ℝ) :
    value L a b m (word A d (n+1)) s t =
      value L a b m (word A (BinarySheetShift.up A d) n)
        (pullAngle a b m (bit A d) s) (shoulderLevel (m+1)*t) := by
  rw [value,value,angle_step,pow_succ,mul_assoc]

theorem profile_step (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) (q : ℤ) (d : 𝓕) (n : ℕ)
    (s t : ℝ) :
    halve (bit A d) (profile L a b m q (word A d (n+1)) s t) =
      profile L a b m q (word A (BinarySheetShift.up A d) n)
        (pullAngle a b m (bit A d) s) (shoulderLevel (m+1)*t) := by
  apply back_injective (word A (BinarySheetShift.up A d) n)
  rw [← back_initial,decode,decode,value_step]

end LeanLibrary.SheetProfiles
