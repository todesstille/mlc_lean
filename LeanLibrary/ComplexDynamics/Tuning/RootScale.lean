module

public import LeanLibrary.ComplexDynamics.Tuning.RootDistortion

/-! Quantitative displacement on a full neighborhood of the root. -/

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

open scoped Classical in
/-- Complex scale of the square of the multiplier displacement. -/
def rootScale (n : ℕ) (J : Set ℂ) (w c : ℂ) :=
  if IsSatellite n J then (c-w)^2 else c-w

open scoped Classical in
def rootCoefficient (n : ℕ) (J : Set ℂ) (g : ℂ → ℂ) :=
  if IsSatellite n J then ((deriv g 1)⁻¹)^2 else 2 / deriv (deriv g) 1

theorem rootScale_ne (n : ℕ) (J : Set ℂ) (hc : c ≠ w) : rootScale n J w c ≠ 0 := by
  unfold rootScale
  split
  · exact pow_ne_zero _ (sub_ne_zero.mpr hc)
  · exact sub_ne_zero.mpr hc

theorem rootScale_zero (n : ℕ) (J : Set ℂ) (w : ℂ) :
    Tendsto (rootScale n J w) (𝓝 w) (𝓝 0) := by
  have hh : Continuous (rootScale n J w) := by
    unfold rootScale
    by_cases h : IsSatellite n J <;> simp [h] <;> fun_prop
  simpa [rootScale] using hh.tendsto w

variable {ι : Type} {l : Filter ι} {C Z Y : ι → ℂ} {L : ι → ℝ}

theorem root_scale_limit (h : Seed α β m w J) (hg : DiskChart (m+1) J g)
    (hc : Tendsto C l (𝓝[≠] w)) (hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i)) :
    rootCoefficient (m+1) J g ≠ 0 ∧ Tendsto
      (fun i => (value (m+1) (C i,Z i)-1)^2 / rootScale (m+1) J w (C i)) l
      (𝓝 (rootCoefficient (m+1) J g)) := by
  by_cases hs : IsSatellite (m+1) J
  · obtain ⟨hn,ht⟩ := satellite_root_rate h.wake h.root hg hs hc hf
    simp only [rootCoefficient,rootScale,ite_true,hs,← div_pow]
    exact ⟨pow_ne_zero _ (inv_ne_zero hn),ht.pow 2⟩
  obtain ⟨hn,ht⟩ := primitive_root_rate h.wake h.root hg hs hc hf
  simp only [rootCoefficient,rootScale,ite_false,hs]
  exact ⟨div_ne_zero two_ne_zero hn,ht⟩

theorem Seed.uniform_scale (h : Seed α β m w J) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ c in 𝓝[≠] w, ∀ z, OtherFixed α β m c z →
      ‖value (m+1) (c,z)-1‖^2 ≤ R * ‖rootScale (m+1) J w c‖ := by
  obtain ⟨g,hg⟩ := uniformization_closed h.root.1
  let R := ‖rootCoefficient (m+1) J g‖+1
  refine ⟨R,by unfold R; positivity,?_⟩
  by_contra hn
  obtain ⟨C,hC,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [not_forall] at he
  choose Z hZ hh using he
  have ht := (root_scale_limit h hg hC (.of_forall hZ)).2.norm
  obtain ⟨i,hi,hne⟩ := ((ht.eventually (gt_mem_nhds (show ‖rootCoefficient (m+1) J g‖ < R
    by unfold R; linarith))).and (hC.eventually self_mem_nhdsWithin)).exists
  change ‖(value (m+1) (C i,Z i)-1)^2 / rootScale (m+1) J w (C i)‖ < R at hi
  rw [norm_div,norm_pow,div_lt_iff₀ (norm_pos_iff.mpr (rootScale_ne _ _ hne))] at hi
  exact hh i hi.le

/-- Uniform in the target, period and choice of straightening, including
distortion bounds that diverge arbitrarily fast. -/
theorem Seed.local_root_estimate (h : Seed α β m w J) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ c in 𝓝[≠] w, ∀ d B, StraightensTo α β m w c d →
      LocalChartBound α β m c d B →
      ‖d-1/4‖ ≤ A * (‖rootScale (m+1) J w c‖ + ((B-1)*‖rootScale (m+1) J w c‖)^2) := by
  obtain ⟨R,hR,hr⟩ := h.uniform_scale
  obtain ⟨M,hM,hm⟩ := local_root_distortion h.wake
  let A := max R (8*(M*R)^2)
  have ht := root_multiplier h.wake (ball_mem_nhds (1:ℂ) one_pos)
  refine ⟨A,hR.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hr,hm,mem_nhdsWithin_of_mem_nhds ht] with c hc hc' hv d B hd hb
  obtain ⟨z,hz,e,he,he'⟩ := hc' d B hd hb
  have hh := hc z hz
  have hu : ‖value (m+1) (c,z)‖ ≤ 2 := by
    have hu := dist_triangle (value (m+1) (c,z)) 1 0
    rw [dist_zero_right,dist_zero_right,norm_one] at hu
    linarith [mem_ball.mp (hv z hz)]
  have hp := sub_nonneg.mpr hb.1
  have hq := he'.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hp hM.le))
  have hq' := pow_le_pow_left₀ (norm_nonneg _) hq 2
  refine (cusp_displacement hu (hd.target h.wake) he).trans ?_
  rw [mul_add]
  refine add_le_add (hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) ?_
  refine (mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact le_of_eq (by ring)

theorem Seed.root_estimate (h : Seed α β m w J) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ c in 𝓝[≠] w, ∀ d B, StraightensTo α β m w c d →
      ChartBound α β m c d B →
      ‖d-1/4‖ ≤ A * (‖rootScale (m+1) J w c‖ + ((B-1)*‖rootScale (m+1) J w c‖)^2) := by
  obtain ⟨A,hA,he⟩ := h.local_root_estimate
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with c hc d B hd hb using hc d B hd hb.localize

end LeanLibrary.Tuning
