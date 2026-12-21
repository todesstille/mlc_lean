module

public import LeanLibrary.ComplexDynamics.Tuning.RadialOrder

/-! The exterior-to-exterior embedding extends through the disk center. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.HybridRigidity LeanLibrary.DirectMotion
open LeanLibrary.RayReciprocity LeanLibrary.KernelEdges LeanLibrary.ClosedRay
open LeanLibrary.PositiveOrientation LeanLibrary.RayOrder LeanLibrary.DynamicalRays
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.Surgery Bornology
variable {E : ℂ → ℂ} {L : ℂ × ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem series_pole (hc : ExteriorChart c g) :
    Tendsto (externalPoint g) (𝓝[≠] (0 : ℂ)) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((chart_at_infinity hc.toExternalSeries).2.2 b)] with z hz ht
  exact (ht hz).le

theorem chart_zero (hc : ExteriorChart c g) : Tendsto (diskCoord g) (cobounded ℂ) (𝓝 0) := by
  have hf : ∀ᶠ z in cobounded ℂ, z ∈ outside c := by
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [(filled_compact c).compl_mem_cocompact] with z hz
    exact outside_iff.mpr hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hf,tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (4/ε))]
    with z hz h
  have ha := coord_maps hc hz
  have he : z * diskCoord g z = g (diskCoord g z) := by
    conv_lhs => lhs; rw [← (inverse_on hc).2 hz]
    exact div_mul_cancel₀ _ (disk_ne ha)
  have ht := hc.bound _ ha.1
  rw [← he,norm_mul,mul_comm] at ht
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_right (ht.trans_lt ((div_lt_iff₀' hε).mp h)) (norm_nonneg _)

theorem direct_centered (hh : PlaneQC H) (x : ℂ) :
    ∃ B, ContinuousOn B ({x}ᶜ : Set ℂ) ∧
      ∀ z ≠ x, Complex.exp (B z) = (H z - H x)/(z-x) := by
  obtain ⟨U,l,ho,hi,hl,he⟩ := hh.direct {x} x (mem_singleton x)
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x (hi (mem_singleton _))
  let F : ℂ → ℂ := fun z => H (z+x)
  have hf : Injective F := fun _ _ h => add_right_cancel (H.injective h)
  have hw : windingOne F (r/2) := by
    have hm : MapsTo (fun z => z+x) (sphere 0 (r/2)) (U ∩ {x}ᶜ) := by
      intro z hz
      have hz' : dist (z+x) x = r/2 := by
        simpa [dist_eq_norm] using mem_sphere.mp hz
      exact ⟨hu (mem_ball.mpr (hz'.trans_lt (half_lt_self hr))),
        ne_of_apply_ne (fun a => dist a x) (by rw [hz',dist_self]; positivity)⟩
    refine ⟨_,hl.comp (show ContinuousOn (fun z => z+x) _ by fun_prop) hm,fun z hz => ?_⟩
    simpa [F] using he _ (hm hz)
  obtain ⟨A,hA,hA'⟩ := direct_of_circle (by unfold F; fun_prop) hf (half_pos hr) hw
  refine ⟨A ∘ (fun z => z-x),hA.comp (by fun_prop)
    (fun z hz => sub_ne_zero.mpr (show z ≠ x from hz)),fun z hz => ?_⟩
  simpa [F] using hA' (z-x) (sub_ne_zero.mpr hz)

end LeanLibrary.Tuning
