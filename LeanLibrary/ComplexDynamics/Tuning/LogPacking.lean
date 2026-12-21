module

public import LeanLibrary.ComplexDynamics.Tuning.ProbeBands

/-! Counting separated logarithmic displacements modulo full turns. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}


private def band (M : ℝ) (z : ℂ) := ⌊z.re + M⌋₊

private def tile (M : ℝ) (z : ℂ) :=
  Complex.log (Complex.exp z) + (M:ℂ) - (band M z:ℂ)

private theorem tile_bound {M : ℝ} (hz : |z.re| ≤ M) :
    tile M z ∈ closedBall 0 (1 + Real.pi) := by
  have ha := Nat.floor_le (show 0 ≤ z.re + M by linarith [(abs_le.mp hz).1])
  have hb := Nat.lt_floor_add_one (z.re + M)
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · simp only [tile,band,sub_re,add_re,log_re,norm_exp,Real.log_exp,ofReal_re,natCast_re]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa [tile,log_im] using Complex.abs_arg_le_pi (Complex.exp z)

private theorem tile_exp {M : ℝ} (he : band M z = band M w) :
    Complex.exp (z + (tile M w - tile M z)) = Complex.exp w := by
  rw [tile,tile,he,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,
    Complex.exp_add,Complex.exp_sub,Complex.exp_log (Complex.exp_ne_zero _),
    Complex.exp_log (Complex.exp_ne_zero _),mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

/-- Packing on the logarithmic cylinder. A sample may use any lift and any
of four colours. The bound is linear in the real width, even for arbitrarily
many turns and without any bound on the imaginary parts. -/
theorem cylinder_packing (hε : 0 < ε) :
    ∃ P : ℝ, 0 < P ∧ ∀ {α : Type} [Fintype α] (L : α → ℂ) (k : α → Fin 4)
      (M : ℝ), 0 ≤ M → (∀ i, |(L i).re| ≤ M) →
      (∀ i j, k i = k j → ∀ w, Complex.exp w = Complex.exp (L j) →
        ‖w - L i‖ < ε → i = j) → (Fintype.card α : ℝ) ≤ P * (2*M + 1) := by
  classical
  obtain ⟨S,_,hS,hc⟩ := (isCompact_closedBall (0:ℂ) (1+Real.pi)).finite_cover_balls
    (half_pos hε)
  let := hS.fintype
  refine ⟨4*(Fintype.card S:ℝ)+1, by positivity, ?_⟩
  intro α _ L k M hM hL hsep
  have hcov (i : α) : ∃ v : S, dist (tile M (L i)) v < ε/2 := by
    obtain ⟨v,hv,hd⟩ := mem_iUnion₂.mp (hc (tile_bound (hL i)))
    exact ⟨⟨v,hv⟩,hd⟩
  choose v hv using hcov
  let b : α → Fin (⌊2*M⌋₊ + 1) := fun i =>
    ⟨band M (L i),Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(abs_le.mp (hL i)).2]))⟩
  have hi : Injective (fun i => (b i,k i,v i)) := by
    intro i j hij
    obtain ⟨hb,hk,hv'⟩ := Prod.mk.inj hij |>.imp_right Prod.mk.inj
    apply hsep i j hk _ (tile_exp (M := M) (z := L i) (w := L j) (congrArg Fin.val hb))
    rw [add_sub_cancel_left,← dist_eq_norm]
    have hj := hv j
    rw [← hv'] at hj
    exact (dist_triangle_right _ _ (v i:ℂ)).trans_lt (by linarith [hv i])
  have hcard := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_prod,Fintype.card_fin] at hcard
  calc
    _ ≤ ((⌊2*M⌋₊:ℝ) + 1) * (4 * (Fintype.card S:ℝ)) := by exact_mod_cast hcard
    _ ≤ (2*M+1) * (4 * (Fintype.card S:ℝ)+1) := by
      gcongr
      · exact Nat.floor_le (by positivity)
      · linarith
    _ = _ := mul_comm _ _

end LeanLibrary.Tuning
