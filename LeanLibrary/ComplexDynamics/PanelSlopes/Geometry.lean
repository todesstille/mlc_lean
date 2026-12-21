module

public import LeanLibrary.ComplexDynamics.PanelRoofs.Result

/-! Variable-depth transport of the two sloping boundaries. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelSlopes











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
open LeanLibrary.CorrectedContours LeanLibrary.WindowSlices
variable {E : ℂ → ℂ →L[ℝ] ℂ} {a s t : ℝ}

open LeanLibrary.PanelRoofs
open LeanLibrary.DyadicContours LeanLibrary.ModelLayers LeanLibrary.PanelIntegrals
variable {x : ℝ}
open LeanLibrary.SheetRayFormula

open LeanLibrary.SheetRayFormula

def trace (d : 𝓕) (k : ℕ) (x : ℝ) :=
  err R d (axial (R.m+1) k b x) (track k b x)

def speed (k : ℕ) (b : Bool) : ℂ := 1+(if b then -sign k else sign k) • I

def term (d : 𝓕) (k : ℕ) (x : ℝ) :=
  coeff R d (axial (R.m+1) k b x) (track k b x) * speed k b

def side (d : 𝓕) (k : ℕ) := ∫ x in level k..2*level k, term R b d k x

theorem at_zero : level (0:ℕ) = 1/16 := by norm_num [level]

theorem axial_zero (hx : 0 < x) (hu : x ≤ 1/8) : axial (R.m+1) 0 b x ∈ panel := by
  simp only [axial,panel,mem_ofPred_eq,loc_re,loc_im,ite_true,heightLaw]
  refine ⟨by positivity,pow_le_one₀ (by positivity) (by linarith),?_⟩
  cases b <;> norm_num [edge]

theorem half_height (x : ℝ) :
    heightLaw (R.m+1) (x/2) = ratio R * heightLaw (R.m+1) x := by
  unfold heightLaw ratio shoulderLevel
  rw [show 8*(x/2) = (8*x)/2 by ring,div_pow,div_eq_inv_mul]

theorem down_same (x : ℝ) :
    down R b (axial (R.m+1) 0 b x) = axial (R.m+1) 0 b (x/2) := by
  cases b <;> simp [down,axial,half_height,edge]

theorem down_switch (n : ℕ) (x : ℝ) :
    down R (!b) (axial (R.m+1) 0 b x) = axial (R.m+1) (n+1) (!b) (x/2) := by
  cases b <;> simp [down,axial,half_height,edge,ratio]

theorem half_same (x : ℝ) : halve b (track 0 b x) = track 0 b (x/2) := by
  apply Complex.ext
  · rw [halve_re];simp [track]
  · rw [halve_im]
    cases b <;> simp [track,TrapezoidIntegral.low,origin,sign,edge,BinaryRayOrder.digit];ring

theorem half_switch (n : ℕ) (x : ℝ) :
    halve (!b) (track 0 b x) = track (n+1) (!b) (x/2) := by
  apply Complex.ext
  · rw [halve_re];simp [track]
  · rw [halve_im]
    cases b <;> simp [track,TrapezoidIntegral.low,origin,sign,edge,BinaryRayOrder.digit] <;> ring

theorem speed_eq (n : ℕ) : speed (n+1) (!b) = speed 0 b := by
  cases b <;> simp [speed,sign]

end LeanLibrary.PanelSlopes
