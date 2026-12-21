module

public import LeanLibrary.ComplexDynamics.ProjectedBand.Projection

/-! ProjectedBand — Sector. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProjectedBand

open Complex Function Set Filter Metric Topology

open LeanLibrary.ExternalBand LeanLibrary.PhysicalFlightMarks LeanLibrary.RootPetal
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledIteration LeanLibrary.HolomorphicCollar LeanLibrary.LiftedHorn

variable {c u v w z x : ℂ} {n l m q M : ℕ} {Y G : ℂ → ℂ → ℂ}
variable {C δ K h R D ρ t : ℝ} {S A : Set ℂ}
open LeanLibrary.PrimaryFlightWindow
open LeanLibrary.PerturbedRayWindow LeanLibrary.ScaledHornProjection
variable {τ : ℝ}
open LeanLibrary.SuccessiveCharts

/-- Angle measured in turns for use with the original markings. -/
def turns (z : ℂ) := z.im / (2 * Real.pi)
def sector (n : ℕ) (h τ : ℝ) :=
  {z : ℂ | z.re ∈ interval n h ∧ |turns z| ≤ τ*z.re}

theorem arg_eq (v z : ℂ) : arg v z = v * direction (turns z) := by
  unfold arg direction turns
  push_cast
  have hn := ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 2
  field_simp

theorem sector_compact (hh : 0 < h) (ht : 0 < τ) (n : ℕ) :
    IsCompact (sector n h τ) := by
  refine isCompact_iff_isClosed_bounded.mpr ⟨?_,?_⟩
  · have hc : Continuous turns := continuous_im.div_const _
    exact (isClosed_Icc.preimage continuous_re).inter
      (isClosed_le hc.abs (continuous_const.mul continuous_re))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨factor n*h+τ*(factor n*h)*(2*Real.pi),?_⟩
  intro z hz
  obtain ⟨⟨hl,hu⟩,ha⟩ := hz
  have hp := Real.pi_pos
  rw [turns,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
    div_le_iff₀ (by positivity)] at ha
  rw [mem_closedBall,dist_zero_right]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos (hh.trans_le hl)]
  exact add_le_add hu (ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu ht.le) (by positivity)))

theorem band_subset (hh : 0 < h) (ht : 0 < τ) (n : ℕ) : band n h ⊆ sector n h τ := by
  rintro _ ⟨t,h',rfl⟩
  refine ⟨h',?_⟩
  simp only [turns,ofReal_im,zero_div,abs_zero,ofReal_re]
  exact mul_nonneg ht.le (hh.le.trans h'.1)

theorem wide (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ l m C δ ρ R, 0 < ρ ∧ ρ ≤ 1/4 ∧ ∃ τ > (0:ℝ),
      ∀ᶠ n in atTop, ∃ Y G,
        let v := label id 1 n
        let h := startHeight n j
        Frame n l m j C δ Y G v h ρ K j R ∧
        Window n l m C δ Y G v h ρ K j R (sector n h τ) := by
  obtain ⟨δ,hδ,C,hC,h⟩ := RootPetal.data
  obtain ⟨l,hl⟩ := h.exists
  have hh : ∀ n : ℕ, ∃ Y G, (∃ Y G, Data n l C δ Y G) → Data n l C δ Y G := by
    intro n
    by_cases hn : ∃ Y G, Data n l C δ Y G
    · obtain ⟨Y,G,hg⟩ := hn
      exact ⟨Y,G,fun _ => hg⟩
    exact ⟨0,0,fun h => (hn h).elim⟩
  choose P Q hp using hh
  have hd : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n) := hl.mono hp
  have hs := hd.exists.choose_spec.size
  filter_upwards [wide_compacts hK,eventually_gt_atTop 0] with j hj hj'
  obtain ⟨S,T,hS,hT,hs',ht',r,hr,τ,hτ,hst⟩ := hj
  obtain ⟨m,R,hR,r',hr',hδ',h₂⟩ := readings hK (Nat.cast_pos.mpr hj') hS hT hs' ht' hC hδ hd
  refine ⟨l,m,C,δ,min r r',R,lt_min hr hr',(min_le_right _ _).trans (hδ'.trans hs),τ,hτ,?_⟩
  filter_upwards [hd,hst,h₂,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*C+2*R+m+l+10))]
    with n hn hv hw hn' hn''
  have ha {u : ℂ} (hu : u ∈ ball (-1:ℂ) (min r r')) :=
    hv u (ball_subset_ball (min_le_left _ _) hu)
  have hy : Window n l m C δ (P n) (Q n) (label id 1 n) (startHeight n j)
      (min r r') K j R (sector n (startHeight n j) τ) := by
    refine ⟨fun _ h' => h'.1.1,?_⟩
    intro u hu z hz
    unfold raw stripRay
    rw [arg_eq]
    exact (hw u (ball_subset_ball (min_le_right _ _) hu)).2 _ ((ha hu).2.2 _ hz.1 _ hz.2)
  refine ⟨P n,Q n,⟨hn,hC,lt_min hr hr',(min_le_right _ _).trans hδ',hn'',hR,
    first_period hn',height_pos _ _,fun _ hu => (ha hu).2.1,?_,?_⟩,hy⟩
  · intro u hu
    obtain ⟨h₁,h₂,_,h₃⟩ := (hw u (ball_subset_ball (min_le_right _ _) hu)).1 _ (ha hu).1
    exact ⟨h₁,h₂,h₃⟩
  intro u hu t ht
  have hy' := hy.safe _ hu (t:ℂ) (band_subset (height_pos n j) hτ n ⟨t,ht,rfl⟩)
  rw [raw_axis] at hy'
  unfold Safe at hy'
  rw [sub_neg_eq_add] at hy'
  exact hy'

end LeanLibrary.ProjectedBand
