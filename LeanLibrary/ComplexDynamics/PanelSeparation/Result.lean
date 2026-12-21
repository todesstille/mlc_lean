module

public import LeanLibrary.ComplexDynamics.PanelSeparation.Shift

/-! PanelSeparation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelSeparation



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

open LeanLibrary.PhysicalSheetOrbit
variable (R : TraceData c e p M V)

open LeanLibrary.PhysicalRayPanels
open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon
variable {d f : Family e p M V (seriesAt e)} {l j : ℕ} {i : ℤ}

theorem unique_panel {k : ℤ × ℤ} (hz : z ∈ SideRectangles.strip (ratio R))
    (hw : w ∈ SideRectangles.strip (ratio R))
    (he : panelMap R d z + shift R.P k = panelMap R f w) :
    d = f ∧ z = w ∧ k = 0 := by
  obtain ⟨ht,rfl,hk,hm⟩ := recover_shift R hz hw he
  unfold panelMap entry at he
  rw [← deck_shift R.lift.forward] at he
  have hh := R.Y.injective he
  rw [shift,hk,Int.cast_zero,zero_mul,zero_add,← hm] at hh
  obtain ⟨hs,hu⟩ := args R (included hz)
  obtain ⟨hd,hv⟩ := same R.A (model_pos R d hs hu.1) ht hh
  exact ⟨hd,rfl,Prod.ext hk hv⟩

def patch (d : 𝓕) := panelMap R d '' SideRectangles.strip (ratio R)

theorem separate : Separate R.P (patch R) := by
  rintro d f z k ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain ⟨hd,_,hk⟩ := unique_panel R hx hy he.symm
  exact ⟨hd,hk⟩

theorem measurable (d : 𝓕) : MeasurableSet (patch R d) := by
  have ho : IsOpen (SideRectangles.strip (ratio R)) := by
    exact (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter
      ((isOpen_lt continuous_const continuous_im).inter
      ((isOpen_lt continuous_im continuous_const).inter
      ((isOpen_lt continuous_const continuous_re).union
      ((isOpen_lt continuous_const continuous_im).inter
       (isOpen_lt continuous_im continuous_const))))))
  exact (ho.measurableSet.image_of_continuousOn_injOn ((panel_cont R d).mono included)
    ((panel_inj R d).mono included))

open MeasureTheory
open scoped ENNReal

theorem finite (d : 𝓕) : volume (patch R d) ≠ ∞ := by
  let _ : Countable 𝓕 := ExteriorSheets.countable R.A.chart R.A.critical R.A.linear rfl
  have hh := (separate R).volume_bound (log_positive rfl R.linear.expands) (measurable R)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_tsum (fun i => volume (patch R i)) d).trans hh)

theorem areas :
    Summable (fun d => area (patch R d)) ∧ ∑' d, area (patch R d) ≤ 2*Real.pi*R.P.re := by
  let _ : Countable 𝓕 := ExteriorSheets.countable R.A.chart R.A.critical R.A.linear rfl
  exact (separate R).area_bound (log_positive rfl R.linear.expands) (measurable R)

end LeanLibrary.PanelSeparation
