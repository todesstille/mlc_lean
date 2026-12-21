module

public import LeanLibrary.ComplexDynamics.SlopeReindexing.Result

/-! Transport the correction and its differential under simultaneous binary rescaling. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCorrespondence











open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays LeanLibrary.SlopeReindexing
open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.SideRectangles
open LeanLibrary.PolygonCorrespondence LeanLibrary.Tuning
variable {c e M z w : ℂ} {p n m k : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V) (b : Bool)

/-- Simultaneous physical and model coordinates of one discrepancy. -/
def err (d : 𝓕) (w z : ℂ) := panelMap R d w - R.Y (R.A.map d z)

def coeff (d : 𝓕) (w z : ℂ) := err R d w z * deriv (R.A.map d) z

def down (w : ℂ) :=
  loc (ratio R*w.re) ((if b then 1-ratio R else 0)+ratio R*w.im)

theorem angular (w : ℂ) :
    argAt R (down R b w) = pullAngle R.a R.b R.m b (argAt R w) := by
  cases b <;> simp [argAt,down,pullAngle,ratio,shoulderLevel,width,div_eq_mul_inv] <;> ring

theorem radial (w : ℂ) : htAt R (down R b w) = shoulderLevel (R.m+1)*htAt R w := by
  simp [htAt,down,ratio];ring

theorem down_panel (hw : w ∈ panel) : down R b w ∈ panel := by
  have hh := low R
  have ht := small R
  simp only [down,panel,mem_ofPred_eq,loc_re,loc_im,mem_Icc]
  have hl := mul_nonneg hh.le hw.2.2.1
  have hu := mul_le_of_le_one_right hh.le hw.2.2.2
  refine ⟨mul_pos hh hw.1,(mul_le_of_le_one_right hh.le hw.2.1).trans (by linarith),?_⟩
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> constructor <;> linarith

theorem err_step (d : 𝓕) (hw : w ∈ panel) (hz : 0 < z.re) :
    err R (reorder R.A (d,b)) w z = err R d (down R b w) (halve b z) := by
  obtain ⟨hs,ht⟩ := args R hw
  obtain ⟨hu,hb⟩ := up_step R.A d b
  have hh := correction_eq R (reorder R.A (d,b)) hs ht.1 hz
  rw [hu,hb,← angular,← radial] at hh
  exact hh

theorem deriv_step (d : 𝓕) (hz : 0 < z.re) :
    deriv (R.A.map (reorder R.A (d,b))) z = deriv (R.A.map d) (halve b z)/2 := by
  obtain ⟨i,hi⟩ := step_link R.A d b
  have hv : HasDerivAt (halve b) (1/2) z :=
    ((hasDerivAt_id' z).add_const _).div_const _
  have hf := ((R.A.full d).sheet.analytic _ (halve_pos hz b)).differentiableAt.hasDerivAt
  have hg := ((hf.comp z hv).add_const ((((d.val.1+1)/p:ℕ):ℂ)*M)).add_const
    (i*PeriodExtension.vertical)
  have he := hg.congr_of_eventuallyEq
    (show R.A.map (reorder R.A (d,b)) =ᶠ[𝓝 z] _ from
      (isOpen_lt continuous_const continuous_re).eventually_mem hz |>.mono fun x hx => hi.eq x hx)
  rw [he.deriv];ring

theorem coeff_step (d : 𝓕) (hw : w ∈ panel) (hz : 0 < z.re) :
    coeff R (reorder R.A (d,b)) w z = coeff R d (down R b w) (halve b z)/2 := by
  rw [coeff,coeff,deriv_step R b d hz,err_step R b d hw hz]
  ring

end LeanLibrary.PanelCorrespondence
