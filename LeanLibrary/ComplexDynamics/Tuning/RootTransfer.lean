module

public import LeanLibrary.ComplexDynamics.Tuning.RootRate
public import LeanLibrary.ComplexDynamics.Tuning.RepellingComparison

/-! Transfer from the nonvertex multiplier to the straightened parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.HyperbolicComponents LeanLibrary.MilnorUniformization
open LeanLibrary.ParabolicRoots LeanLibrary.BoundaryExtension LeanLibrary.CardioidPortrait
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.ReturnFilledSet LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnLocus LeanLibrary.CanonicalRays

variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

open Bornology LeanLibrary.FixedPairUniqueness

variable {B : ℝ}

/-- A bound on the forward distortion of *some* straightening.
No selected family of charts or continuity in parameters is required. -/
def ChartBound (α β : ℝ) (m : ℕ) (c d : ℂ) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∃ x y U D V, Geometry c α β m x y U D V ∧
    ∃ H, Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H ∧
      ∀ K : Set ℂ, IsBounded K → Surgery.Controlled B K H

/-- Only the distortion near a repelling nonvertex fixed point enters
the estimate. The neighborhood in `Controlled` may depend on the point
and the chart. The global plane chart still exists with its own bound. -/
def LocalChartBound (α β : ℝ) (m : ℕ) (c d : ℂ) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∃ x y U D V, Geometry c α β m x y U D V ∧
    ∃ H, Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H ∧
      ∀ z ∈ trapped c (m+1) U, z ≠ x → (quadraticMap c)^[m+1] z = z →
        1 < ‖value (m+1) (c,z)‖ → Surgery.Controlled B {z} H

theorem ChartBound.localize (h : ChartBound α β m c d B) : LocalChartBound α β m c d B := by
  obtain ⟨hB,x,y,U,D,V,M,H,hH,hb⟩ := h
  exact ⟨hB,x,y,U,D,V,M,H,hH,fun z _ _ _ _ => hb {z} isBounded_singleton⟩

theorem StraightensTo.chart_bound (h : StraightensTo α β m w c d) (hc : c ≠ w) :
    ∃ B, ChartBound α β m c d B := by
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := h.resolve_left fun he => hc he.1
  obtain ⟨B,hB,hb⟩ := hH.plane.bound
  exact ⟨B,hB,_,_,_,_,_,M,H,hH,fun K hK => (hb K hK).1⟩

/-- The nonvertex fixed point exists even over the closed cardioid.
The image of the marked vertex cannot be the double fixed point. -/
theorem second_fixed (M : Geometry c α β m x y U D V)
    (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D) d H) :
    ∃ z, z ∈ staysIn ((quadraticMap c)^[m+1]) D ∧ z ≠ x ∧
      (quadraticMap c)^[m+1] z = z ∧ quadraticMap d (H z) = H z := by
  have hs := M.filled_set.2.2.1
  obtain ⟨_,_,hi,he⟩ := hH.topological.conjugates
  have hv := he _ (hi hs.vertex)
  rw [hs.fixed] at hv
  have hf : quadraticMap d (1-H x) = 1-H x := by
    change (1-H x)^2 + d = 1-H x
    change H x = (H x)^2 + d at hv
    linear_combination -hv
  obtain ⟨z,hz,hz'⟩ := hH.topological.filled_image.symm.subset
    (cycle_filled one_pos (show IsPeriodicPt _ 1 (1-H x) from hf))
  rw [← hz'] at hf
  refine ⟨z,hz,?_,H.injective ((he _ (hi hz)).trans hf),hf⟩
  rintro rfl
  have hp := minimalPeriod_eq_one_iff_isFixedPt.mpr hf
  have hval : value 1 (d,H z) = 1 := by
    change deriv (quadraticMap d) (H z) = 1
    rw [deriv_quadraticMap]
    linear_combination hz'
  have hder := (pull_multiplier hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp hs.onto.subset) hs.vertex one_pos hp hval (by simp)).2
  rw [iterate_one] at hder
  exact M.repels.ne (by rw [hder,norm_one])

theorem LocalChartBound.transfer (h : LocalChartBound α β m c d B) :
    ∃ z, OtherFixed α β m c z ∧ ∃ e : ℂ,
      d = cardioidParam (value (m+1) (c,z) * Complex.exp e) ∧
      ‖e‖ ≤ (B-1) * max (Real.log ‖value (m+1) (c,z)‖) 0 := by
  obtain ⟨hB,x,y,U,D,V,M,H,hH,hb⟩ := h
  rw [← M.thick.exactSet] at hH
  obtain ⟨z,hz,hx,hf,hg⟩ := second_fixed M hH
  refine ⟨z,⟨x,y,U,D,V,M,by rwa [← M.thick.exactSet],hx,hf⟩,?_⟩
  let f := (quadraticMap c)^[m+1]
  by_cases ha : ‖deriv f z‖ ≤ 1
  · refine ⟨0,?_,by rw [norm_zero]; exact mul_nonneg (by linarith) (le_max_right _ _)⟩
    rw [Complex.exp_zero,mul_one]
    exact (fixed_parameter M.restriction.1.1 hH hz hf rfl ha).2
  have hr := lt_of_not_ge ha
  have hn : deriv (quadraticMap d) (H z) ≠ 0 := by
    intro ht
    have hh := (pull_multiplier hH ((differentiable_quadraticMap c).iterate _)
      (image_subset_iff.mp M.filled_set.2.2.1.onto.subset) hz one_pos
      (minimalPeriod_eq_one_iff_isFixedPt.mpr hg) ht (by simp)).2
    rw [iterate_one] at hh
    exact ha (by rw [show deriv f z = 0 from hh,norm_zero]; norm_num)
  obtain ⟨_,ho,hi,he⟩ := hH.topological.conjugates
  have hc := hb z (by rwa [← M.thick.exactSet]) hx hf hr
  obtain ⟨e,he',hh⟩ := repelling_log_bound_at hH.plane hB hc (((differentiable_quadraticMap c).iterate (m+1)).analyticAt z)
    hf hr ((differentiable_quadraticMap d) _).hasDerivAt
    (Eventually.mono (ho.mem_nhds (hi hz)) he) hn
  change ∃ e, d = cardioidParam (deriv f z * Complex.exp e) ∧
    ‖e‖ ≤ (B-1) * max (Real.log ‖deriv f z‖) 0
  refine ⟨e,?_,by rwa [max_eq_left (Real.log_pos hr).le]⟩
  rw [he',mul_div_cancel₀ _ (norm_pos_iff.mp (zero_lt_one.trans hr))]
  exact fixed_multiplier_cardioid hg

theorem ChartBound.transfer (h : ChartBound α β m c d B) :
    ∃ z, OtherFixed α β m c z ∧ ∃ e : ℂ,
      d = cardioidParam (value (m+1) (c,z) * Complex.exp e) ∧
      ‖e‖ ≤ (B-1) * max (Real.log ‖value (m+1) (c,z)‖) 0 :=
  h.localize.transfer

end LeanLibrary.Tuning
