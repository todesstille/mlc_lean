module

public import LeanLibrary.ComplexDynamics.Tuning.RootContinuity

/-! Asymptotic expansion of straightening across the wake at controlled distortion. -/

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

variable {ι : Type} {l : Filter ι} {C Y T E S : ι → ℂ} {L : ι → ℝ} {a : ℂ}

/-- Transfer a complex leading coefficient through a multiplicative
perturbation of strictly lower order than the multiplier displacement. -/
theorem perturbed_cusp (ht : Tendsto T l (𝓝[≠] 1))
    (hs : Tendsto (fun i => (T i-1)^2 / S i) l (𝓝 a))
    (he : Tendsto (fun i => E i / (T i-1)) l (𝓝 0)) :
    Tendsto (fun i => (cardioidParam (T i * Complex.exp (E i)) - 1/4) / S i)
      l (𝓝 (-a/4)) := by
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hn := ht.eventually self_mem_nhdsWithin
  have hh : Tendsto E l (𝓝 0) := by
    have hu := he.mul (ht'.sub_const 1)
    rw [zero_mul] at hu
    exact hu.congr' (hn.mono fun _ hi => div_mul_cancel₀ _ (sub_ne_zero.mpr hi))
  have hd := ((Complex.differentiable_exp.analyticAt 0).dslope 0).continuousAt.tendsto.comp hh
  have hm : Tendsto (fun i => (T i * Complex.exp (E i)-1)/(T i-1)) l (𝓝 1) := by
    have hu := (((ht'.mul he).mul hd).add_const 1)
    rw [mul_zero,zero_mul,zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [hn] with i hi
    have hk : T i - 1 ≠ 0 := sub_ne_zero.mpr hi
    have hq := sub_smul_dslope Complex.exp 0 (E i)
    rw [sub_zero,smul_eq_mul,Complex.exp_zero] at hq
    rw [comp_apply]
    field_simp
    linear_combination T i * hq
  have hu := (((hm.pow 2).mul hs).neg.div_const 4)
  rw [one_pow,one_mul] at hu
  refine hu.congr' ?_
  filter_upwards [hn] with i hi
  have hk : T i - 1 ≠ 0 := sub_ne_zero.mpr hi
  rw [cusp_difference,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hk)]
  ring

/-- At moderate distortion, straightening has the same leading coefficient
as on the central component. In the satellite case the denominator is
the square of the *complex* displacement. -/
theorem Seed.local_root_asymptotic (h : Seed α β m w J) (hg : DiskChart (m+1) J g)
    (hc : Tendsto C l (𝓝[≠] w)) (hd : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hb : ∀ᶠ i in l, LocalChartBound α β m (C i) (Y i) (L i))
    (hl : Tendsto (fun i => (L i-1)^2 * ‖rootScale (m+1) J w (C i)‖) l (𝓝 0)) :
    Tendsto (fun i => (Y i-1/4) / rootScale (m+1) J w (C i)) l
      (𝓝 (-rootCoefficient (m+1) J g / 4)) := by
  obtain ⟨M,hM,he⟩ := local_root_distortion h.wake
  obtain ⟨R,hR,hr⟩ := h.uniform_scale
  obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp ((hc.eventually he).and (hd.and hb))
  choose! Z hZ hE using fun i hi => (hu i hi).1 _ _ (hu i hi).2.1 (hu i hi).2.2
  choose! E hY hB using hE
  have hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i) := eventually_of_mem hU hZ
  let T i := value (m+1) (C i,Z i)
  have ht := (root_chart_limit h.wake h.root hg hc hf).1
  have hs := (root_scale_limit h hg hc hf).2
  have hv : Tendsto (fun i => E i / (T i-1)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := ((hl.mul_const (M^2 * R)).sqrt)
    rw [zero_mul,Real.sqrt_zero] at hh
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hU,hc.eventually hr,ht.eventually self_mem_nhdsWithin] with i hi hr' hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (show T i ≠ 1 from hn))
    have hq : ‖E i / (T i - 1)‖ ≤ (L i - 1) * M * ‖T i - 1‖ := by
      rw [norm_div,div_le_iff₀ hp,mul_assoc _ ‖T i-1‖,← sq]
      exact hB i hi
    refine hq.trans (Real.le_sqrt_of_sq_le ?_)
    have hx : ‖T i-1‖^2 ≤ R * ‖rootScale (m+1) J w (C i)‖ := hr' _ (hZ i hi)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq ?_
    ring
  exact (perturbed_cusp (T:=T) (S:=fun i => rootScale (m+1) J w (C i)) ht hs hv).congr'
    (eventually_of_mem hU fun i hi => by simp only [hY i hi,T])

theorem Seed.root_asymptotic (h : Seed α β m w J) (hg : DiskChart (m+1) J g)
    (hc : Tendsto C l (𝓝[≠] w)) (hd : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hb : ∀ᶠ i in l, ChartBound α β m (C i) (Y i) (L i))
    (hl : Tendsto (fun i => (L i-1)^2 * ‖rootScale (m+1) J w (C i)‖) l (𝓝 0)) :
    Tendsto (fun i => (Y i-1/4) / rootScale (m+1) J w (C i)) l
      (𝓝 (-rootCoefficient (m+1) J g / 4)) :=
  h.local_root_asymptotic hg hc hd (hb.mono fun _ hi => hi.localize) hl

end LeanLibrary.Tuning
