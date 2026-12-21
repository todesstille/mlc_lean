module

public import LeanLibrary.ComplexDynamics.Tuning.RootScale

/-! Forward continuity at the cusp and the distortion necessary to violate it. -/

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

/-- Any target a fixed distance from the cusp requires large distortion
in every realizing chart, with a threshold uniform over those targets. -/
theorem Seed.local_root_obstruction (h : Seed α β m w J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ c in 𝓝[≠] w, ∀ d B, StraightensTo α β m w c d →
      LocalChartBound α β m c d B → ε ≤ ‖d-1/4‖ →
      δ ≤ (B-1) * ‖rootScale (m+1) J w c‖ := by
  obtain ⟨A,hA,he⟩ := h.local_root_estimate
  have hp := div_pos hε (mul_pos (by norm_num : (0:ℝ) < 2) hA)
  have ht := (rootScale_zero (m+1) J w).norm
  rw [norm_zero] at ht
  refine ⟨_,Real.sqrt_pos.mpr hp,?_⟩
  filter_upwards [he,mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds hp))]
    with c hc hc' d B hd hb hd'
  have hu := hd'.trans (hc d B hd hb)
  have hv := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp hc'
  apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hb.1) (norm_nonneg _))
  rw [Real.sq_sqrt hp.le,div_le_iff₀ (by positivity : 0 < 2*A)]
  linarith

variable {ι : Type} {l : Filter ι} {C Y : ι → ℂ} {L : ι → ℝ}

/-- No restriction on target periods, combinatorics or continuous choice
of charts. The product condition permits diverging dilatations. -/
theorem Seed.local_root_continuity (h : Seed α β m w J) (hc : Tendsto C l (𝓝 w))
    (hd : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hb : ∀ᶠ i in l, C i ≠ w → LocalChartBound α β m (C i) (Y i) (L i))
    (hl : Tendsto (fun i => (L i-1) * ‖rootScale (m+1) J w (C i)‖) l (𝓝 0)) :
    Tendsto Y l (𝓝 (1/4:ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := h.local_root_obstruction hε
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [hd,hb,hc.eventually he,hl.eventually (gt_mem_nhds hδ)]
    with i hi hb' he' hl'
  by_cases hn : C i = w
  · rwa [hi.cusp.mpr hn,dist_self]
  rw [dist_eq_norm]
  exact lt_of_not_ge (fun hu => not_le.mpr hl' (he' hn _ _ hi (hb' hn) hu))

theorem Seed.bounded_local_distortion (h : Seed α β m w J) (hc : Tendsto C l (𝓝 w))
    (hd : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hb : ∀ᶠ i in l, C i ≠ w → LocalChartBound α β m (C i) (Y i) B) :
    Tendsto Y l (𝓝 (1/4:ℂ)) := by
  apply h.local_root_continuity hc hd hb
  simpa only [comp_apply,norm_zero,mul_zero] using
    (((rootScale_zero (m+1) J w).comp hc).norm.const_mul (B-1))

theorem Seed.root_obstruction (h : Seed α β m w J) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ c in 𝓝[≠] w, ∀ d B, StraightensTo α β m w c d →
      ChartBound α β m c d B → ε ≤ ‖d-1/4‖ →
      δ ≤ (B-1) * ‖rootScale (m+1) J w c‖ := by
  obtain ⟨δ,hδ,he⟩ := h.local_root_obstruction hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with c hc d B hd hb using hc d B hd hb.localize

theorem Seed.root_continuity (h : Seed α β m w J) (hc : Tendsto C l (𝓝 w))
    (hd : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hb : ∀ᶠ i in l, C i ≠ w → ChartBound α β m (C i) (Y i) (L i))
    (hl : Tendsto (fun i => (L i-1) * ‖rootScale (m+1) J w (C i)‖) l (𝓝 0)) :
    Tendsto Y l (𝓝 (1/4:ℂ)) :=
  h.local_root_continuity hc hd (hb.mono fun _ hi hn => (hi hn).localize) hl

theorem Seed.bounded_distortion (h : Seed α β m w J) (hc : Tendsto C l (𝓝 w))
    (hd : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hb : ∀ᶠ i in l, C i ≠ w → ChartBound α β m (C i) (Y i) B) :
    Tendsto Y l (𝓝 (1/4:ℂ)) :=
  h.bounded_local_distortion hc hd (hb.mono fun _ hi hn => (hi hn).localize)

end LeanLibrary.Tuning
