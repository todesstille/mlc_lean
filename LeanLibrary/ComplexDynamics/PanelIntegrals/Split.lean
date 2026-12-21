module

public import LeanLibrary.ComplexDynamics.PanelIntegrals.Axial

/-! PanelIntegrals — Split. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelIntegrals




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

open LeanLibrary.DyadicContours LeanLibrary.PanelSupply LeanLibrary.PhysicalRayPanels
variable {S : ℂ → ℂ}

theorem pieces (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hu : ∀ x, HasDerivAt γ u x) (hn : 2 ≤ N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) code (S ∘ PanelSupply.read) K r s t)
    (hp : 0 ≤ a) (hab : a ≤ b)
    (hl : heightLaw N a = 2*tick (k*N+j)) (hh : heightLaw N b = 2*tick (k*N))
    (hm : j ≤ N)
    (hr : ∀ x ∈ Icc a b, γ x ∈ slit ∧ dist (D (γ x)) v ≤ R) :
    ‖part S D v (axial N k b₀) γ u a b‖ ≤ (∑ i ∈ Finset.range j, r b₀ (k*N+i))*R := by
  induction j generalizing a with
  | zero =>
    have he : a = b := by
      by_contra ht
      exact (power_strict hn hp (lt_of_le_of_ne hab ht)).ne (hl.trans hh.symm)
    subst b
    simp [part,corrected]
  | succ j ih =>
    rw [← Nat.add_assoc,tick_step] at hl
    have hupp : 2*tick (k*N+j) ≤ 2*tick (k*N) := by
      by_cases hj : j = 0
      · simp [hj]
      · linarith [PhysicalSideBounds.ordered (show k*N < k*N+j by omega),tick_pos (k*N)]
    have he : Continuous (heightLaw N) := by unfold heightLaw;fun_prop
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hab he.continuousOn
      (show 2*tick (k*N+j) ∈ Icc (heightLaw N a) (heightLaw N b) from
        ⟨hl.le.trans (by linarith [tick_pos (k*N+j)]),hupp.trans hh.ge⟩)
    have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    have ht : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1 le_rfl
    have h₁ := sloping ha hf hu hn (hc.long b₀ (k*N+j)) hp hx.1 hm hl hx'
      (fun z hz => hr z (hs hz))
    have h₂ := ih (hp.trans hx.1) hx.2 hx' (by omega) (fun z hz => hr z (ht hz))
    have hxz := axial_maps (b₀:=b₀) (j:=j+1) hn hp
      (by rw [← Nat.add_assoc,tick_step];exact hl) hh
    rw [← join_at ha hf hu (fun x hx => (hr x hx).1) hxz (axial_cont ..) v hx,Finset.sum_range_succ,add_mul,add_comm
      ((∑ i ∈ Finset.range j, r b₀ (k*N+i))*R)]
    exact (norm_add_le ..).trans (add_le_add h₁ h₂)

end LeanLibrary.PanelIntegrals
