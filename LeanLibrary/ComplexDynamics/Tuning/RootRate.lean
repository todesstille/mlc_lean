module

public import LeanLibrary.ComplexDynamics.Tuning.RootChart

/-! Linear and quadratic response of the unmarked multiplier. -/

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

theorem first_quotient_derivative (ha : AnalyticAt ℂ g 1) :
    deriv (dslope g 1) 1 = deriv (deriv g) 1 / 2 := by
  let h := dslope g 1
  have hh : AnalyticAt ℂ h 1 := ha.dslope 1
  have he : (fun t => (t-1) * h t) = (fun t => g t - g 1) :=
    funext fun t => sub_smul_dslope g 1 t
  have h₁ : deriv g =ᶠ[𝓝 1] fun t => h t + (t-1) * deriv h t := by
    filter_upwards [hh.eventually_analyticAt] with t ht
    have H := (((hasDerivAt_id' t).sub_const 1).fun_mul ht.differentiableAt.hasDerivAt).deriv
    rw [he,deriv_sub_const,one_mul] at H
    exact H
  rw [h₁.deriv_eq]
  have H := (hh.differentiableAt.hasDerivAt.fun_add
    (((hasDerivAt_id' (1:ℂ)).sub_const 1).fun_mul hh.deriv.differentiableAt.hasDerivAt)).deriv
  rw [H]
  change deriv h 1 = _
  ring

/-- After subtracting the linear term, the second divided difference
extends to the multiplier one, including when the linear term vanishes. -/
theorem root_jet (ha : AnalyticAt ℂ g 1) :
    Tendsto (fun t => (g t - g 1 - (t-1) * deriv g 1) / (t-1)^2)
      (𝓝[≠] (1:ℂ)) (𝓝 (deriv (deriv g) 1 / 2)) := by
  rw [← first_quotient_derivative ha]
  refine (ha.dslope 1).differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  rw [slope_def_field,dslope_same,dslope_of_ne _ ht,slope_def_field]
  field_simp

variable {ι : Type} {l : Filter ι} {C Z : ι → ℂ}

/-- The root is approached from genuinely punctured multiplier values.
Here and below the limiting phase of the small fixed point need not be fixed. -/
theorem root_chart_limit (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : DiskChart (m+1) J g) (hc : Tendsto C l (𝓝[≠] w))
    (hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i)) :
    Tendsto (fun i => value (m+1) (C i,Z i)) l (𝓝[≠] 1) ∧
      ∀ᶠ i in l, g (value (m+1) (C i,Z i)) = C i := by
  have he := ((hc.eventually (root_chart_capture hw hr hg)).and hf).mono
    (fun i hi => hi.1 _ hi.2)
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨tendsto_root_multiplier hw
    (hc.mono_right nhdsWithin_le_nhds) hf,?_⟩,he⟩
  filter_upwards [he,hc.eventually self_mem_nhdsWithin] with i hi hn
  intro ht
  exact hn (hi.symm.trans ((congrArg g (show value (m+1) (C i,Z i) = 1 from ht)).trans
    (root_chart_value hr hg)))

theorem root_second_order (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : DiskChart (m+1) J g) (hc : Tendsto C l (𝓝[≠] w))
    (hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i)) :
    Tendsto (fun i => (C i - w - (value (m+1) (C i,Z i)-1) * deriv g 1) /
      (value (m+1) (C i,Z i)-1)^2) l (𝓝 (deriv (deriv g) 1 / 2)) := by
  obtain ⟨ht,he⟩ := root_chart_limit hw hr hg hc hf
  obtain ⟨_,_,hi,ha,_⟩ := hg.holomorphic
  refine ((root_jet (ha 1 (hi (by simp [closedDisk])))).comp ht).congr' ?_
  filter_upwards [he] with i he'
  simp only [comp_apply,he',root_chart_value hr hg]

/-- At primitive roots the squared multiplier displacement has a
nonzero first derivative in the parameter along arbitrary approaches. -/
theorem primitive_root_rate (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : DiskChart (m+1) J g) (hn : ¬ IsSatellite (m+1) J) (hc : Tendsto C l (𝓝[≠] w))
    (hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i)) :
    deriv (deriv g) 1 ≠ 0 ∧ Tendsto
      (fun i => (value (m+1) (C i,Z i) - 1)^2 / (C i - w)) l (𝓝 (2 / deriv (deriv g) 1)) := by
  have h₀ : deriv g 1 = 0 := not_ne_iff.mp (mt hg.root.mp hn)
  have he := root_second_order hw hr hg hc hf
  obtain ⟨_,_,_,_,hh⟩ := hg.holomorphic
  have h₂ := hh.2 h₀
  refine ⟨h₂,?_⟩
  simpa only [h₀,mul_zero,sub_zero,inv_div] using he.inv₀ (div_ne_zero h₂ two_ne_zero)

theorem satellite_root_rate (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : DiskChart (m+1) J g) (hs : IsSatellite (m+1) J) (hc : Tendsto C l (𝓝[≠] w))
    (hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i)) :
    deriv g 1 ≠ 0 ∧ Tendsto
      (fun i => (value (m+1) (C i,Z i) - 1) / (C i - w)) l (𝓝 (deriv g 1)⁻¹) := by
  obtain ⟨ht,he⟩ := root_chart_limit hw hr hg hc hf
  obtain ⟨_,_,hi,ha,_⟩ := hg.holomorphic
  have hd := (ha 1 (hi (by simp [closedDisk]))).differentiableAt.hasDerivAt.tendsto_slope
  refine ⟨hg.root.mpr hs,((hd.comp ht).inv₀ (hg.root.mpr hs)).congr' ?_⟩
  filter_upwards [he] with i he'
  simp only [comp_apply,slope_def_field,he',root_chart_value hr hg,inv_div]

end LeanLibrary.Tuning
