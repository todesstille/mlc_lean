module

public import LeanLibrary.ComplexDynamics.PhysicalSheetOrbit.History

/-! PhysicalSheetOrbit — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSheetOrbit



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

open LeanLibrary.SheetProfiles

open LeanLibrary.PhysicalInversion LeanLibrary.KoenigsGerms LeanLibrary.StabilizedBranches
open LeanLibrary.LiftDifferentials LeanLibrary.ExteriorPiece

variable (R : TraceData c e p M V)

/-- Difference between the physical trace and the original lifted
hybrid value at a model point. -/
def correction (d : 𝓕) (s t : ℝ) (z : ℂ) : ℂ :=
  entry R d s t - R.Y (R.A.map d z)

theorem correction_eq (d : 𝓕) (hs : s ∈ Icc R.a R.b) (ht : 0 < t) (hz : 0 < z.re) :
    correction R d s t z =
      correction R (BinarySheetShift.up R.A d)
        (pullAngle R.a R.b R.m (bit R.A d) s) (shoulderLevel (R.m+1)*t)
        (halve (bit R.A d) z) := by
  obtain ⟨i,hi⟩ := prev_link R.A d
  have he := SheetProfiles.match_step R.A R.data R.log R.base d hs ht
  have hh (w : ℂ) (hw : 0 < w.re) :
      R.Y (R.A.map d w) =
        R.Y (R.A.map (BinarySheetShift.up R.A d) (halve (bit R.A d) w)) +
          ((((BinarySheetShift.up R.A d).val.1+1)/p:ℕ):ℂ)*R.P + i*PeriodExtension.vertical := by
    rw [hi.eq w hw]
    simpa only [PeriodTiles.shift,Int.cast_natCast,add_assoc] using
      PeriodTiles.deck_shift R.lift.forward (↑(((BinarySheetShift.up R.A d).val.1+1)/p),i)
        (R.A.map (BinarySheetShift.up R.A d) (halve (bit R.A d) w))
  rw [correction,correction,entry,entry,hh _ (model_pos R d hs ht),hh _ hz]
  unfold model
  rw [he]
  ring

theorem entry_cont (d : 𝓕) (hB : 0 < B) :
    ContinuousOn (fun z : ℝ × ℝ => entry R d z.1 z.2)
      (Icc R.a R.b ×ˢ Ioc 0 B) := by
  have hv := SheetProfiles.cont R.A R.data R.log R.base d hB
  have hf := (R.A.full d).sheet.analytic.continuousOn
  exact R.Y.continuous.comp_continuousOn
    (hf.comp hv (fun z hz => model_pos R d hz.1 hz.2.1))

end LeanLibrary.PhysicalSheetOrbit
