module

public import LeanLibrary.ComplexDynamics.CorrectedContours.Result

/-! Use a radial chord inside the closed layer to control the moving edge. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.VanishingCrosscut

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
variable {n m : ℕ} {a b d l x y R : ℝ} {D F : ℂ → ℂ} {g : ℝ → ℝ} {v u : ℂ} {γ : ℝ → ℂ}

open LeanLibrary.CorrectedContours

/-- Both the point on the moving cut and a small chord in the
direction of increasing real part remain on the same closed layer. -/
theorem inside (hy : y ∈ Icc (1/2-level n) (1/2+level n)) (hx : x ∈ Icc 0 (level n)) :
    column (level n) y + (x:ℂ) ∈ layer n := by
  obtain ⟨hl,hu⟩ := hy
  obtain ⟨ha,hb⟩ := hx
  have hh := upper n
  unfold layer column
  simp only [mem_ofPred_eq,add_re,add_im,ofReal_re,ofReal_im,add_zero]
  exact ⟨by linarith,by linarith,by linarith,by linarith,
    Or.inr (abs_le.mpr ⟨by linarith,by linarith⟩)⟩

theorem on_cut (hy : y ∈ Icc (1/2-level n) (1/2+level n)) :
    column (level n) y ∈ layer n := by
  simpa only [ofReal_zero,add_zero] using inside hy (left_mem_Icc.mpr (level_pos n).le)

theorem speed (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hr : ∀ w ∈ layer n, dist (D w) v ≤ R) (hy : y ∈ Icc (1/2-level n) (1/2+level n)) :
    ‖deriv D (column (level n) y) * I‖ * (1/2+level n-(1/2-level n)) ≤ 8704*R := by
  let w := column (level n) y
  let r := level n/32
  have hp := level_pos n
  have hw := on_cut hy
  have hs : w+(r:ℂ) ∈ layer n := inside hy ⟨by unfold r;positivity,by unfold r;linarith⟩
  have h := disks ha hi n w hw
  have hh : dist (w+(r:ℂ)) w = r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (by unfold r;positivity)]
  have he := (h.chord (x:=w+(r:ℂ)) (y:=w) (by rw [hh];unfold r ModelSquareSum.width;linarith)
    (by rw [dist_self];exact div_nonneg h.pos.le (by norm_num))).1
  rw [hh] at he
  have hg := he.trans ((dist_triangle _ v _).trans (add_le_add (hr _ hs)
    ((dist_comm v (D w)).le.trans (hr _ hw))))
  rw [norm_mul,norm_I,mul_one]
  unfold w r at hg
  linarith

end LeanLibrary.VanishingCrosscut
