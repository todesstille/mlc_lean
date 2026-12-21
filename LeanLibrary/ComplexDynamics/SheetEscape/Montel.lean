module

public import LeanLibrary.ComplexDynamics.SheetEscape.Certificate

/-! Montel propagation from the end, uniform on compacta and over all base maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetEscape

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

variable {K : Set ℂ} {G : ℕ → ℂ → ℂ} {N : ℕ → ℕ} {ε : ℝ}

theorem end_limit (hN : StrictMono N) (hg : ∀ n, Escape (N n) (G n)) (hu : u ∈ X)
    (hh : (project u).re ≤ -266) : Tendsto (fun n => G n u) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε^2)
  rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hk
  filter_upwards [hN.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
  rw [dist_zero_right]
  by_contra! h
  have ha : (k:ℝ) ≤ N n := by exact_mod_cast hn
  have hb : (k:ℝ) ≤ 266 + 5*N n := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc := mul_le_mul (pow_le_pow_left₀ hε.le h 2) hb
    (Nat.cast_nonneg _) (sq_nonneg _)
  linarith [(hg n).estimate hu hh]

theorem limit_zero (hN : StrictMono N) (hg : ∀ n, Escape (N n) (G n))
    (hf : AnalyticOnNhd ℂ f X) (hl : TendstoLocallyUniformlyOn G f atTop X) :
    EqOn f (fun _ => 0) X := by
  let p := (1/10:ℂ)
  have he : project p = -400 := by norm_num [p,project]
  have hp : p ∈ X := by
    refine ⟨by norm_num [p],?_,?_,Or.inl (by norm_num [p])⟩
    · rw [he]; norm_num
    · rw [he]; norm_num [clear]
  apply hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const X_connected hp
  have ht := (continuous_re.continuousAt.comp (project_analytic hp.1).continuousAt).eventually
    (gt_mem_nhds (show (project p).re < -266 by rw [he]; norm_num))
  filter_upwards [open_X.eventually_mem hp,ht] with z hz hz'
  exact tendsto_nhds_unique (hl.tendsto_at hz) (end_limit hN hg hz (le_of_lt hz'))

theorem uniform_escape (hk : IsCompact K) (hi : K ⊆ X) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G, Escape n G → ∀ u ∈ K, ‖G u‖ < ε := by
  by_contra hn
  obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at h
  choose G hG u hu hbad using h
  have hb : TauCeti.IsLocallyBoundedOn G X := TauCeti.isLocallyBoundedOn_def.mpr (by
    intro L hL _
    refine ⟨9,fun n z hz => ?_⟩
    nlinarith [bounded ((hG n).maps (hL hz))])
  obtain ⟨m,f,hm,hf,hl⟩ := TauCeti.montel open_X
    (fun n => (hG n).analytic.differentiableOn) hb
  have hz := limit_zero (hs.comp hm) (fun n => hG (m n)) (hf.analyticOnNhd open_X) hl
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    ((hl.congr_right hz).mono hi)
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε hε).exists
  have he := hn _ (hu (m n))
  simp only [dist_zero_left] at he
  exact (hbad _).not_gt he

end LeanLibrary.SheetEscape
