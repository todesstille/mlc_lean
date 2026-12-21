module

public import LeanLibrary.ComplexDynamics.NormalizerLimit.Domain

public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-! Reciprocals of the normalized factors form a locally bounded family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizerLimit

open LeanLibrary.InouShishikura LeanLibrary.SchlichtReciprocal
open LeanLibrary.StripSeed LeanLibrary.AbelSampling LeanLibrary.NormalizedTransit
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {φ : ℂ → ℂ} {α : ℕ → ℂ} {h : ℕ → ℂ → ℂ} {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem disk_bound {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : ‖diskParam w‖ ≤ 8 := by
  have hn := mem_ball_zero_iff.mp hw
  have hr : 1/2 ≤ ‖1+w/2‖ := by
    have hh := norm_le_norm_sub_add (1:ℂ) (-(w/2))
    rw [sub_neg_eq_add,norm_neg,norm_div,norm_one,Complex.norm_two] at hh
    linarith
  change ‖(-2:ℂ) * w / (1 + w / 2)^2‖ ≤ _
  rw [norm_div,norm_mul,norm_neg,Complex.norm_two,norm_pow,div_le_iff₀ (by positivity)]
  nlinarith

theorem lower (h : IsNormalizer φ) (hz : z ∈ domainV) (ht : ‖φ z‖ < 1/2) :
    ‖z‖ ≤ 16*‖φ z‖ := by
  let g := invFunOn φ domainV
  have hl : LeftInvOn g φ domainV := h.injOn.leftInvOn_invFunOn
  have hg : g 0 = 0 := by simpa [h.map_zero] using hl origin
  have hi {w : ℂ} (hw : w ∈ ball (0:ℂ) (1/2)) :
      AnalyticAt ℂ g w ∧ g w ∈ closedBall (g 0) 8 := by
    obtain ⟨t,ht',rfl⟩ := cover_half h hw
    have hm := diskParam_geometry.2.2 ht'
    obtain ⟨ha,hd⟩ := normal_regular h domain_open hm
    have he : g ∘ φ =ᶠ[𝓝 (diskParam t)] id :=
      (domain_open.eventually_mem hm).mono fun _ hz => hl hz
    refine ⟨(analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp (analyticAt_id.congr he.symm),?_⟩
    rw [hl hm,hg,mem_closedBall_zero_iff]
    exact disk_bound ht'
  have ha : DifferentiableOn ℂ g (ball 0 (1/2)) :=
    fun _ hw => (hi hw).1.differentiableAt.differentiableWithinAt
  have hb := Complex.dist_le_div_mul_dist_of_mapsTo_ball ha (fun _ hw => (hi hw).2)
    (mem_ball_zero_iff.mpr ht)
  rw [hl hz,hg,dist_zero_right,dist_zero_right] at hb
  linarith

def reciprocal (φ : ℂ → ℂ) (z : ℂ) := (dslope φ 0 z)⁻¹

theorem reciprocal_value (h : IsNormalizer φ) : reciprocal φ 0 = 1 := by
  rw [reciprocal,dslope_same,h.deriv_zero,inv_one]

theorem reciprocal_ne (h : IsNormalizer φ) (hz : z ∈ domainV) : reciprocal φ z ≠ 0 := by
  by_cases hn : z = 0
  · rw [hn,reciprocal_value h];exact one_ne_zero
  have he : φ z ≠ 0 := by
    intro ht
    exact hn (h.injOn hz origin (ht.trans h.map_zero.symm))
  rw [reciprocal,dslope_of_ne _ hn,slope_def_field,h.map_zero,sub_zero,sub_zero]
  exact inv_ne_zero (div_ne_zero he hn)

theorem reciprocal_analytic (h : IsNormalizer φ) :
    AnalyticOnNhd ℂ (reciprocal φ) domainV := by
  intro z hz
  have hn : dslope φ 0 z ≠ 0 := by
    intro he
    exact reciprocal_ne h hz (by rw [reciprocal,he,inv_zero])
  exact ((normal_regular h domain_open hz).1.dslope _).inv hn

theorem reciprocal_bound (h : IsNormalizer φ) (hz : z ∈ domainV) :
    ‖reciprocal φ z‖ ≤ 16+2*‖z‖ := by
  by_cases hn : z = 0
  · rw [hn,reciprocal_value h];norm_num
  have he : φ z ≠ 0 := by
    intro ht
    exact hn (h.injOn hz origin (ht.trans h.map_zero.symm))
  rw [reciprocal,dslope_of_ne _ hn,slope_def_field,h.map_zero,sub_zero,sub_zero,inv_div,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr he)]
  rcases lt_or_ge ‖φ z‖ (1/2) with ht|ht
  · nlinarith [lower h hz ht,norm_nonneg z,norm_nonneg (φ z)]
  nlinarith [norm_nonneg z]

theorem formula (h : IsNormalizer φ) (z : ℂ) : z / reciprocal φ z = φ z := by
  rw [reciprocal,div_inv_eq_mul,← smul_eq_mul]
  simpa only [sub_zero,h.map_zero] using sub_smul_dslope φ 0 z

end LeanLibrary.NormalizerLimit
