module

public import LeanLibrary.ComplexDynamics.PanelSlopes.Pair

/-! PanelSlopes — Result. -/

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

theorem scale (n : ℕ) : level n = level (0:ℕ)/(2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← div_div,← ih,Nat.cast_succ,level_step (n:ℝ)]
    ring

theorem paired (d : 𝓕) (n : ℕ) :
    side R (!b) d (n+1) = side R b (splice R.A b d n) 0 := by
  have hh (a : ℝ) : 0 + ((2:ℝ)^(n+1))⁻¹*a = a/2^(n+1) := by
    rw [zero_add,div_eq_inv_mul]
  have hg := intervalIntegral.smul_integral_comp_add_mul
    (a:=level (0:ℕ)) (b:=2*level (0:ℕ)) (term R (!b) d (n+1)) (((2:ℝ)^(n+1))⁻¹) 0
  rw [hh,hh,mul_div_assoc,← scale (n+1),← intervalIntegral.integral_smul] at hg
  rw [side,← hg,side]
  refine intervalIntegral.integral_congr ?_
  intro x hx
  rw [at_zero,uIcc_of_le (by norm_num)] at hx
  dsimp only
  rw [hh,(shift_lane R b d (x:=x) n (by linarith [hx.1]) (by linarith [hx.2])).2,Complex.real_smul]
  push_cast
  ring

theorem tip (d : 𝓕) (n : ℕ) :
    trace R (!b) d (n+1) (level (n+1:ℕ)) =
    trace R b (splice R.A b d n) 0 (level (0:ℕ)) := by
  rw [scale (n+1)]
  exact (shift_lane R b d n (level_pos _) (by rw [at_zero];norm_num)).1.symm

end LeanLibrary.PanelSlopes
