module

public import LeanLibrary.ComplexDynamics.PanelEndpoints.Primitive

/-! PanelEndpoints — Lanes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelEndpoints











open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays LeanLibrary.SlopeReindexing
open LeanLibrary.PhysicalSheetOrbit hiding level
open LeanLibrary.PhysicalRayPanels LeanLibrary.SideRectangles
open LeanLibrary.PolygonCorrespondence
variable {c e M z w : ℂ} {p n m k : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V) (b : Bool)
variable {K : Set ℂ}

open LeanLibrary.PanelCorrespondence
open LeanLibrary.WindowSlices
variable {E : ℂ → ℂ →L[ℝ] ℂ} {a s t : ℝ}

open LeanLibrary.PanelRoofs hiding paired
open LeanLibrary.DyadicContours LeanLibrary.ModelLayers LeanLibrary.PanelIntegrals
variable {x : ℝ}
open LeanLibrary.SheetRayFormula

open LeanLibrary.PanelSlopes
variable {β : ℂ}

open LeanLibrary.PanelCancellation

open LeanLibrary.CorrectedIntegrals
open LeanLibrary.CorrectedContours hiding side
open LeanLibrary.PanelSlopes
variable {γ φ : ℝ → ℂ} {v u : ℂ}

def endAt (d : 𝓕) (v : ℂ) (k : ℕ) (x : ℝ) :=
  endpoint R d v (axial (R.m+1) k b x) (track k b x)

def lower (d : 𝓕) (v : ℂ) (k : ℕ) := endAt R b d v k (level k)
def upper (d : 𝓕) (v : ℂ) (k : ℕ) := endAt R b d v k (2*level k)

theorem internal (d : 𝓕) (v : ℂ) (n : ℕ) :
    lower R b d v (n+1) = upper R b d v (n+2) := by
  have he : 2*level (n+2:ℕ) = level (n+1:ℕ) := by
    rw [show n+2=n+1+1 by rfl,Nat.cast_succ (n+1),← level_step]
  simp only [lower,upper,he,endAt,track,axial,sign,origin,Nat.succ_ne_zero,ite_false]

theorem lane_eq (d : 𝓕) (v : ℂ) (k : ℕ) :
    lane (R.m+1) (panelMap R d) (branch d) v k b -
      CorrectedContours.segment R.Y (branch d) v (track k b) (speed k b) (level k) (2*level k) =
        PanelSlopes.side R b d k - upper R b d v k + lower R b d v k := by
  have hn : 2 ≤ R.m+1 := Tuning.wake_long R.data.wake
  have hh : ∀ t, HasDerivAt (track k b) (speed k b) t := by
    cases b
    · rw [left_path]
      exact side_speed _ _
    · rw [right_path]
      exact side_speed _ _
  have hx : level k ≤ 2*level k := by linarith [level_pos k]
  exact compare R d v hx hh (fun _ hz => layer_slit _ (track_layer _ hz)) (axial_cont ..)
    (axial_maps hn (level_pos _).le (power_at ..) (power_top ..))

def ends (d : 𝓕) (v : ℂ) (k : ℕ) :=
  upper R false d v k - upper R true d v k

theorem lanes (d : 𝓕) (v : ℂ) (k : ℕ) :
    pair (R.m+1) (panelMap R d) (branch d) v k - turn R.Y (branch d) v k =
      PanelSlopes.side R false d k - PanelSlopes.side R true d k -
      ends R d v k + (lower R false d v k - lower R true d v k) := by
  have hf := lane_eq R false d v k
  have ht := lane_eq R true d v k
  rw [left_path] at hf
  rw [right_path] at ht
  simp only [speed,Bool.false_eq_true,ite_true,ite_false] at hf ht
  rw [pair,turn,CorrectedContours.slopes,CorrectedContours.side,CorrectedContours.side,ends]
  linear_combination hf - ht

end LeanLibrary.PanelEndpoints
