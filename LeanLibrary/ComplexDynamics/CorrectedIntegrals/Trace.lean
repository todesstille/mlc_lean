module

public import LeanLibrary.ComplexDynamics.PolygonTruncation.Result

/-! Path integrals corrected by endpoint increments and controlled by variation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CorrectedIntegrals

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
variable {a b d l x y R K : ℝ} {S V W : ℝ → ℂ} {g : ℝ → ℝ} {v : ℂ}

/-- The subtracted primitive leaves an integral of -(V-v) against
increments of S. No derivative of the trace S enters the definition. -/
def corrected (S V W : ℝ → ℂ) (v : ℂ) (a b : ℝ) :=
  (∫ x in a..b, S x * W x) - S b * (V b - v) + S a * (V a - v)

structure Data (S V W : ℝ → ℂ) (v : ℂ) (g : ℝ → ℝ) (R a b : ℝ) : Prop where
  ord : a ≤ b
  trace : ContinuousOn S (Icc a b)
  speed : ContinuousOn W (Icc a b)
  velocity : ∀ x ∈ Icc a b, HasDerivAt V (W x) x
  radius : ∀ x ∈ Icc a b, dist (V x) v ≤ R
  change : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (S x) (S y) ≤ g y - g x

theorem join (hs : ContinuousOn S (Icc a b)) (hw : ContinuousOn W (Icc a b))
    (v : ℂ) (V : ℝ → ℂ) (hx : x ∈ Icc a b) :
    corrected S V W v a x + corrected S V W v x b = corrected S V W v a b := by
  have hc : ContinuousOn (fun t => S t*W t) (Icc a b) := hs.mul hw
  have he := intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc hx.1 (hc.mono (Icc_subset_Icc le_rfl hx.2)))
    (ContinuousOn.intervalIntegrable_of_Icc hx.2 (hc.mono (Icc_subset_Icc hx.1 le_rfl)))
    (μ:=volume)
  unfold corrected
  rw [← he]
  ring

theorem Data.restrict (h : Data S V W v g R a b) (hxy : x ≤ y) (hi : Icc x y ⊆ Icc a b) :
    Data S V W v g R x y :=
  ⟨hxy,h.trace.mono hi,h.speed.mono hi,fun t ht => h.velocity t (hi ht),
    fun t ht => h.radius t (hi ht),fun r hr s hs => h.change r (hi hr) s (hi hs)⟩

theorem Data.mono (h : Data S V W v g R a b) : MonotoneOn g (Icc a b) :=
  fun _ hx _ hy hxy => sub_nonneg.mp (dist_nonneg.trans (h.change _ hx _ hy hxy))

theorem Data.expand (h : Data S V W v g R a b) :
    corrected S V W v a b =
    (∫ x in a..b, (S x-S a)*W x) - (S b-S a)*(V b-v) := by
  have h₁ : IntervalIntegrable (fun x => S x*W x) volume a b := ContinuousOn.intervalIntegrable_of_Icc h.ord (μ:=volume) (h.trace.mul h.speed)
  have h₂ := ContinuousOn.intervalIntegrable_of_Icc h.ord (μ:=volume) h.speed
  have he : (∫ x in a..b, W x) = V b - V a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le h.ord];exact h.velocity) h₂
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub h₁ (h₂.const_mul (S a)),
    intervalIntegral.integral_const_mul,he,corrected]
  ring

theorem crude (h : Data S V W v g R a b) (hk : ∀ x ∈ Icc a b, ‖W x‖ ≤ K) :
    ‖corrected S V W v a b‖ ≤ (g b-g a)*(R+K*(b-a)) := by
  have ha := left_mem_Icc.mpr h.ord
  have hb := right_mem_Icc.mpr h.ord
  have he (x) (hx : x ∈ Icc a b) : ‖S x-S a‖ ≤ g b - g a := by
    rw [← dist_eq_norm,dist_comm]
    exact (h.change a ha x hx hx.1).trans (sub_le_sub (h.mono hx hb hx.2) le_rfl)
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (C := (g b-g a)*K) (f:=fun x => (S x-S a)*W x) (by
      rw [uIoc_of_le h.ord]
      intro x hx
      rw [norm_mul]
      exact mul_le_mul (he x (Ioc_subset_Icc_self hx)) (hk x (Ioc_subset_Icc_self hx))
        (norm_nonneg _) ((norm_nonneg _).trans (he b hb)))
  rw [abs_of_nonneg (sub_nonneg.mpr h.ord)] at ht
  have hd := h.radius b hb
  rw [dist_eq_norm] at hd
  rw [h.expand]
  refine (norm_sub_le ..).trans ((add_le_add ht (show _ ≤ (g b-g a)*R from ?_)).trans (le_of_eq ?_))
  · rw [norm_mul]
    exact mul_le_mul (he b hb) hd (norm_nonneg _) ((norm_nonneg _).trans (he b hb))
  · ring

end LeanLibrary.CorrectedIntegrals
