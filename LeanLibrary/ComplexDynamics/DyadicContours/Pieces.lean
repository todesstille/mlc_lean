module

public import LeanLibrary.ComplexDynamics.PolygonCorrespondence.Result

/-! Collect exactly N physical pieces into one model layer on either side. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicContours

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

theorem power_strict (hn : 2 ≤ N) (ha : 0 ≤ a) (hb : a < b) :
    heightLaw N a < heightLaw N b := by
  unfold heightLaw
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)

theorem power_at (k N : ℕ) :
    heightLaw N (level k) = 2*tick (k*N+N) := by
  change tick k ^ N = _
  rw [tick_power,tick_power,← inv_pow,← pow_mul,Nat.succ_mul,pow_succ _ (k*N+N),mul_inv]
  ring_nf
  simp only [one_div]

theorem power_top (k N : ℕ) :
    heightLaw N (2*level k) = 2*tick (k*N) := by
  change (8*(2*level k))^N = _
  rw [show 8*(2*level k) = 2*tick k by unfold tick;ring,tick_power,tick_power,
    pow_succ _ k,pow_succ _ (k*N),mul_inv,mul_inv,
    show 2*((2^k:ℝ)⁻¹*2⁻¹) = (2^k:ℝ)⁻¹ by ring,← inv_pow,← pow_mul]
  ring_nf
  simp only [one_div]

theorem pieces (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hu : ∀ x, HasDerivAt γ u x) (hn : 2 ≤ N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ D) K r s t)
    (hp : 0 ≤ a) (hab : a ≤ b)
    (hl : heightLaw N a = 2*tick (k*N+j)) (hh : heightLaw N b = 2*tick (k*N))
    (hm : ∀ i < j, ∀ x ∈ Icc a b, traceAt T (shoulderLevel N)
      (loc (heightLaw N x) (edge b₀ (base (shoulderLevel N) (tick (k*N+i))))) (γ x))
    (hr : ∀ x ∈ Icc a b, γ x ∈ slit ∧ dist (D (γ x)) v ≤ R) :
    ‖segment F D v γ u a b‖ ≤ (∑ i ∈ Finset.range j, r b₀ (k*N+i))*R := by
  induction j generalizing a with
  | zero =>
    have he : a = b := by
      by_contra ht
      exact (power_strict hn hp (lt_of_le_of_ne hab ht)).ne (hl.trans hh.symm)
    subst b
    simp [CorrectedContours.segment,corrected]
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
    have h₁ := sloping ha hf hu hn (hc.long b₀ (k*N+j)) hp hx.1 hl hx'
      (fun z hz => hm j j.lt_succ_self z (hs hz)) (fun z hz => hr z (hs hz))
    have h₂ := ih (hp.trans hx.1) hx.2 hx'
      (fun i hi z hz => hm i (by omega) z (ht hz)) (fun z hz => hr z (ht hz))
    rw [← split_at ha hf hu (fun x hx => (hr x hx).1) v hx,Finset.sum_range_succ,add_mul,add_comm
      ((∑ i ∈ Finset.range j, r b₀ (k*N+i))*R)]
    exact (norm_add_le ..).trans (add_le_add h₁ h₂)

end LeanLibrary.DyadicContours
