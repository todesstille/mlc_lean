module

public import LeanLibrary.ComplexDynamics.Tuning.RootParent

/-! Quadratic radial control for all marked wakes. -/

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

variable {p : ℂ → ℂ} {r : ℝ}

theorem square_distance_one (t : ℂ) : ‖t-1‖^2 = ‖t‖^2 + 1 - 2*t.re := by
  rw [Complex.sq_norm,normSq_sub,normSq_one,map_one,mul_one,normSq_eq_norm_sq]

/-- At every admissible multiplier, the companion stays out of the
open disk. This turns the linear norm bound into a quadratic radial one. -/
theorem Companion.radial (h : Companion n g p r) (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[≠] (1:ℂ), NoAttractor n (g t) →
      max (Real.log ‖t‖) 0 ≤ M * ‖t-1‖^2 := by
  obtain ⟨ha,hv,hd,he⟩ := h
  let L := ‖deriv p 1‖ + 1
  let R := ‖deriv (deriv p) 1 / 2‖ + 1
  have hL : 0 < L := by unfold L; positivity
  have hR : 0 < R := by unfold R; positivity
  refine ⟨1 + (2*R+L^2)/r,by positivity,?_⟩
  have h₁ := ha.differentiableAt.hasDerivAt.tendsto_slope.norm.eventually
    (gt_mem_nhds (show ‖deriv p 1‖ < L by unfold L; linarith))
  have h₂ := (root_jet ha).norm.eventually
    (gt_mem_nhds (show ‖deriv (deriv p) 1 / 2‖ < R by unfold R; linarith))
  filter_upwards [h₁,h₂,he,self_mem_nhdsWithin] with t hl hq ht ht' hn
  have hu := ht hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (show t ≠ 1 from ht'))
  change ‖slope p 1 t‖ < L at hl
  change ‖(p t - p 1 - (t-1) * deriv p 1) / (t-1)^2‖ < R at hq
  rw [slope_def_field,hv,norm_div,div_lt_iff₀ hp] at hl
  rw [hv,hd,norm_div,norm_pow,div_lt_iff₀ (by positivity)] at hq
  have he' := (le_abs_self _).trans ((abs_re_le_norm _).trans hq.le)
  simp only [sub_re,one_re,mul_re,neg_re,ofReal_re,neg_im,ofReal_im,neg_zero,mul_zero,
    sub_zero] at he'
  have hl' := pow_le_pow_left₀ (norm_nonneg _) hl.le 2
  rw [square_distance_one,mul_pow] at hl'
  have hh : r * (‖t‖^2-1) ≤ (r + 2*R + L^2) * ‖t-1‖^2 := by
    have H := congrArg (fun u => r*u) (square_distance_one t)
    nlinarith only [H,he',hl',one_le_pow₀ hu (n:=2)]
  have hbound : ‖t‖^2 - 1 ≤ (1 + (2*R+L^2)/r) * ‖t-1‖^2 := by
    apply le_of_mul_le_mul_left _ hr
    refine hh.trans_eq ?_
    field_simp
    ring
  apply max_le _ (by positivity)
  by_cases ht0 : ‖t‖ ≤ 1
  · exact (Real.log_nonpos (norm_nonneg _) ht0).trans (by positivity)
  have ht1 := lt_of_not_ge ht0
  exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans ht1)).trans
    (le_trans (by nlinarith : ‖t‖-1 ≤ ‖t‖^2-1) hbound)

/-- One constant works for every fixed point and every approach in the
wake outside the parameters with an attracting full return. -/
theorem root_radial (hw : WakeData α β m w) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ c in 𝓝[≠] w, NoAttractor (m+1) c → ∀ z, OtherFixed α β m c z →
      max (Real.log ‖value (m+1) (c,z)‖) 0 ≤ M * ‖value (m+1) (c,z)-1‖^2 := by
  obtain ⟨J,hJ⟩ := seed_exists hw
  obtain ⟨g,hg⟩ := uniformization_closed hJ.root.1
  obtain ⟨r,p,hr,hp⟩ := root_companion hJ.root hg
  obtain ⟨M,hM,he⟩ := hp.radial hr
  obtain ⟨S,hS,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  refine ⟨M,hM,?_⟩
  filter_upwards [root_chart_capture hw hJ.root hg,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (root_multiplier hw hS)] with c hc hc' ht hn z hz
  have hv := hc _ hz
  have hu : value (m+1) (c,z) ≠ 1 := fun hh =>
    hc' (hv.symm.trans ((congrArg g hh).trans (root_chart_value hJ.root hg)))
  exact hsub (show value (m+1) (c,z) ∈ S ∩ {1}ᶜ from ⟨ht _ hz,hu⟩) (hv.symm ▸ hn)

end LeanLibrary.Tuning
