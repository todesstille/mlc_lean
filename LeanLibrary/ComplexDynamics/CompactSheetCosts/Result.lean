module

public import LeanLibrary.ComplexDynamics.CompactSheetCosts.Distortion

/-! CompactSheetCosts — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactSheetCosts









open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.StabilizedBranches
open LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.OrderedExteriorLift LeanLibrary.HalfPlaneSheets
open LeanLibrary.LiftSmoothing LeanLibrary.WindowSlices LeanLibrary.SchlichtDiskBounds
variable {e M L x y w z : ℂ} {p m n : ℕ} {V : ℂ → ℂ} {K : Set ℂ}
variable {a b c d δ : ℝ} {Y : ℂ ≃ₜ ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e))

/-- Summability on the full sheets, without any restriction to the
principal slit or any control of the dilatation constant. -/
theorem majorant (hk : IsCompact K) (hp : K ⊆ half)
    (hy : Deck Y M L) (hw : HasWeakFDerivOn volume ⊤ (⇑Y) E) :
    ∃ r : 𝓕 → ℝ, Summable r ∧ (∀ i, 0 ≤ r i) ∧
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      dist (Y (A.map i x)) (Y (A.map i y))*‖deriv (A.map i) z‖ ≤ r i := by
  obtain ⟨a,b,c,d,δ,ha,hδ,hi⟩ := enclose hk hp
  obtain ⟨C,hC,hc⟩ := distortion A ha b c d
  have hh := in_half (b:=b) (c:=c) (d:=d) ha
  have hs := SheetPacking.sum A (local_density hw) (nonneg E)
    (repeats (SheetAddresses.expanding A) hy hw) (compact ..) hh
  refine ⟨fun i => (4*δ⁻¹)*(∫ z in A.map i '' window a b c d, density E z)*C,
    (hs.mul_left (4*δ⁻¹)).mul_right C,?_,?_⟩
  · intro i
    exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg (nonneg E))) hC.le
  intro i x hx y hy z hz
  have hz' := inside hδ (hi hz)
  have ht := norm_pos_iff.mpr ((disk A i ha hz').regular (mem_ball_self ha))
  have he := SheetVariation.oscillation ((A.full i).sheet.analytic.mono hh)
    ((A.full i).inj.mono hh) hw (div_pos ht hC) (hc i z hz') hδ (hi hx) (hi hy)
  rwa [← mul_div_assoc,div_le_iff₀ hC] at he

theorem on_slit (i : 𝓕) (hz : z ∈ slit) :
    deriv (branch i) z = deriv (A.map i) z :=
  Filter.EventuallyEq.deriv_eq (((A.full i).eq.symm).eventuallyEq_of_mem
    ((ExteriorSheets.target A.chart A.critical).domain.mem_nhds hz))

end LeanLibrary.CompactSheetCosts
