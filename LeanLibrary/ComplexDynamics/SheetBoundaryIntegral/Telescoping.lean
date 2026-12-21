module

public import LeanLibrary.ComplexDynamics.DyadicContours.Result

/-! Pass from the dyadic row estimates to the weak integral on a full cell. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetBoundaryIntegral

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
open LeanLibrary.CorrectedContours LeanLibrary.SideRectangles LeanLibrary.ExteriorPiece
open LeanLibrary.PhysicalSideBounds

variable {N k n j : ℕ} {a b d l x y R t η : ℝ} {D F T : ℂ → ℂ} {g : ℝ → ℝ}
variable {v u : ℂ} {γ φ : ℝ → ℂ} {K : Set ℂ} {b₀ : Bool}

open LeanLibrary.PolygonCorrespondence
open LeanLibrary.PhysicalSquareSum
variable {r : Bool → ℕ → ℝ} {s : Bool → ℝ}

open LeanLibrary.DyadicContours

open LeanLibrary.PolygonTruncation

theorem inner_split (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (v : ℂ) (n : ℕ) :
    slopes F D v (-1) (1/2) (level (n+1:ℕ)) (1/16) =
    turn F D v (n+1) + slopes F D v (-1) (1/2) (level n) (1/16) := by
  have hx : level n ∈ Icc (level (n+1:ℕ)) (1/16) :=
    ⟨level_anti (by exact_mod_cast n.le_succ),upper n⟩
  have h₁ : MapsTo (bottom (-1) (1/2)) (Icc (level (n+1:ℕ)) (1/16)) slit :=
    fun x hh => cone_slit _ (TrapezoidIntegral.mem.mpr
      ⟨hh,left_mem_Icc.mpr ((cone_valid (n+1)).2 _ hh)⟩)
  have h₂ : MapsTo (bottom (-(-1)) (1-1/2)) (Icc (level (n+1:ℕ)) (1/16)) slit := by
    intro x hh
    rw [← TrapezoidGreen.reverse]
    exact cone_slit _ (TrapezoidIntegral.mem.mpr
      ⟨hh,right_mem_Icc.mpr ((cone_valid (n+1)).2 _ hh)⟩)
  have he : 2*level (n+1:ℕ) = level n := by rw [Nat.cast_succ,← level_step]
  simp only [turn,sign,origin,Nat.succ_ne_zero,ite_false,he,slopes,CorrectedContours.side]
  rw [← split_at ha hf (side_speed _ _) h₁ v hx,← split_at ha hf (side_speed _ _) h₂ v hx]
  abel

theorem rows (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (v : ℂ) (n : ℕ) :
    sidesAt F D v n + fixed F D v = ∑ i ∈ Finset.range (n+1), row F D v i := by
  induction n with
  | zero =>
    have he (d l x : ℝ) : CorrectedContours.side F D v d l x x = 0 := by
      simp [CorrectedContours.side,CorrectedContours.segment,corrected]
    have hs (x : ℝ) : slopes F D v (-1) (1/2) x x = 0 := by simp [slopes,he]
    rw [Nat.zero_add,Finset.sum_range_one]
    simp only [sidesAt,row,turn,sign,origin,ite_true,
      show level (0:ℕ) = 1/16 by norm_num [level],hs,add_zero]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,sidesAt,sidesAt,inner_split ha hf v n,row,
      ite_eq_right (Nat.succ_ne_zero n),add_zero]
    abel

end LeanLibrary.SheetBoundaryIntegral
