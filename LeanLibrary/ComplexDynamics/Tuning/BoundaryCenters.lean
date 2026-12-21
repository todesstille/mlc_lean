module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentAction
public import LeanLibrary.ComplexDynamics.InteriorPeriods.Result
public import TauCeti.Analysis.Complex.BranchLogRoot

/-! Approximation of the parameter boundary by superattracting parameters.
Use bounded Montel on roots of *two successive* critical iterates.
Their limiting moduli cannot both drop below one at a nonzero parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.InteriorPeriods LeanLibrary.CenterRootBijection LeanLibrary.HyperbolicComponents
open LeanLibrary.ClosedComponents LeanLibrary.DiskRadical

namespace BoundaryCenters

variable {a c : ℂ} {r : ℝ} {U : Set ℂ} {g h : ℂ → ℂ} {n : ℕ}

def centers := {c : ℂ | ∃ n : ℕ, 0 < n ∧ IsPeriodicPt (quadraticMap c) n 0}

theorem root_family (hr : 0 < r) (ha : ball a r ⊆ centersᶜ) :
    ∃ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) (ball a r)) ∧
      ∀ n, ∀ c ∈ ball a r, F n c ^ (2^(n+1) : ℕ) = (quadraticMap c)^[n+1] 0 := by
  have := (convex_ball a r).contractibleSpace (isConnected_ball hr).nonempty
  have H (n : ℕ) := iterate_analytic (U := ball a r) (g := fun _ => 0)
    (fun _ _ => analyticAt_const) (n+1)
  have he (n : ℕ) : 0 ∉ (fun c : ℂ => (quadraticMap c)^[n+1] 0) '' ball a r := by
    rintro ⟨c,hc,e⟩
    exact ha hc ⟨n+1,Nat.succ_pos _,e⟩
  have H' (n : ℕ) := TauCeti.exists_differentiableOn_pow_eq (by
    change SimplyConnectedSpace (ball a r)
    infer_instance) isOpen_ball (H n).differentiableOn (he n)
    (show (2^(n+1):ℕ) ≠ 0 by positivity)
  choose F hd hf using H'
  exact ⟨F,hd,fun n c hc => hf n hc⟩

theorem critical_bound (hc : ‖c‖ ≤ 3) (n : ℕ) :
    ‖(quadraticMap c)^[n] 0‖ + 3 ≤ (3:ℝ)^(2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',quadraticMap_def,pow_succ 2, pow_mul]
    have hx := norm_add_le (((quadraticMap c)^[n] 0)^2) c
    rw [norm_pow] at hx
    nlinarith [norm_nonneg ((quadraticMap c)^[n] 0),
      pow_le_pow_left₀ (by positivity) ih 2]

variable {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ}

theorem branch_bound (hu : ∀ c ∈ U, ‖c‖ ≤ 3)
    (he : ∀ n, ∀ c ∈ U, F n c ^ (2^(n+1) : ℕ) = (quadraticMap c)^[n+1] 0) :
    TauCeti.IsLocallyBoundedOn F U := by
  refine TauCeti.isLocallyBoundedOn_def.mpr (fun K hK _ => ⟨3, fun i c hc => ?_⟩)
  have hb := critical_bound (hu c (hK hc)) (i+1)
  rw [← he i c (hK hc),norm_pow] at hb
  by_contra! h
  linarith [pow_lt_pow_left₀ h (by norm_num) (show (2^(i+1):ℕ) ≠ 0 by positivity)]

theorem limit_height (hs : Tendsto s atTop atTop)
    (he : ∀ n, F n c ^ (2^(n+1) : ℕ) = (quadraticMap c)^[n+1] 0)
    (hl : Tendsto (fun n => F (s n) c) atTop (𝓝 (g c))) :
    Real.log (max 1 ‖g c‖) = potential c 0 := by
  have hd : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  have ht := (Polynomial.tendsto_greenApprox hd 0).comp
    ((tendsto_add_atTop_nat 1).comp hs)
  have hp : (0:ℝ) < max 1 ‖g c‖ := by positivity
  apply tendsto_nhds_unique ((tendsto_const_nhds.max hl.norm).log hp.ne')
  apply ht.congr
  intro i
  simp only [Function.comp_apply,Polynomial.greenApprox_def,natDegree_quadraticPoly,
    eval_quadraticPoly_eq_quadraticMap,← he,norm_pow,Nat.cast_ofNat]
  have hh : max 1 ‖F (s i) c‖ ^ (2^(s i+1) : ℕ) = max 1 (‖F (s i) c‖ ^ (2^(s i+1) : ℕ)) := by
    rcases le_total ‖F (s i) c‖ 1 with h|h
    · rw [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h),one_pow]
    · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
  rw [← hh,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  field_simp

theorem critical_small (hs : Tendsto s atTop atTop)
    (he : ∀ n, F n c ^ (2^(n+1) : ℕ) = (quadraticMap c)^[n+1] 0)
    (hl : Tendsto (fun n => F (s n) c) atTop (𝓝 (g c))) (hg : ‖g c‖ < 1) :
    Tendsto (fun n => (quadraticMap c)^[s n+1] 0) atTop (𝓝 0) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hg
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).comp
    ((tendsto_add_atTop_nat 1).comp hs)
  apply squeeze_zero_norm' _ ((tendsto_pow_atTop_nhds_zero_of_lt_one
    ((norm_nonneg _).trans hb.le) hb').comp hp)
  filter_upwards [hl.norm.eventually (gt_mem_nhds hb)] with i hi
  rw [← he,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hi) _

/-- At every parameter away from zero at least one of the two limits
has modulus at least one. This is the only use of the critical recurrence. -/
theorem consecutive (hs : Tendsto s atTop atTop) (hc : c ≠ 0)
    (he : ∀ n, F n c ^ (2^(n+1) : ℕ) = (quadraticMap c)^[n+1] 0)
    (hl : Tendsto (fun n => F (s n) c) atTop (𝓝 (g c)))
    (hk : Tendsto (fun n => F (s n+1) c) atTop (𝓝 (h c))) (hg : ‖g c‖ < 1) :
    1 ≤ ‖h c‖ := by
  by_contra! hh
  have ht := critical_small hs he hl hg
  have hu := critical_small (s := fun n => s n + 1) ((tendsto_add_atTop_nat 1).comp hs) he hk hh
  have hv := (ht.pow 2).add (tendsto_const_nhds (x := c))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at hv
  apply hc
  apply tendsto_nhds_unique hv
  exact hu.congr fun i => by rw [iterate_succ_apply',quadraticMap_def]

theorem height_test (he : Real.log (max 1 ‖g c‖) = potential c 0) :
    ‖g c‖ ≤ 1 ↔ c ∈ mandelbrotSet := by
  rw [← radius_iff, basinRadius, Real.exp_eq_one_iff, neg_eq_zero, ← he]
  constructor
  · intro h
    rw [max_eq_left h,Real.log_one]
  intro h
  have := le_max_left (1:ℝ) ‖g c‖
  have := le_max_right (1:ℝ) ‖g c‖
  rcases Real.log_eq_zero.mp h with e|e|e <;> linarith

theorem limit_impossible (ho : IsOpen U) (hu : IsPreconnected U)
    (ha : a ∈ U) (hm : a ∈ frontier mandelbrotSet)
    (hg : AnalyticOnNhd ℂ g U) (hh : AnalyticOnNhd ℂ h U)
    (hg' : ∀ c ∈ U, ‖g c‖ ≤ 1 ↔ c ∈ mandelbrotSet)
    (hh' : ∀ c ∈ U, ‖h c‖ ≤ 1 ↔ c ∈ mandelbrotSet)
    (hp : ∀ c ∈ U, ‖g c‖ < 1 → 1 ≤ ‖h c‖) : False := by
  have hma : a ∈ mandelbrotSet := isClosed_mandelbrotSet.closure_eq.subset hm.1
  have hga := (hg' a ha).mpr hma
  have hw : ¬ U ⊆ mandelbrotSet := fun hsub => hm.2 (interior_maximal hsub ho ha)
  have hl (c : ℂ) (hc : c ∈ U) : 1 ≤ ‖g c‖ := by
    by_contra! hlt
    have hle : IsLocalMax (norm ∘ h) c := by
      filter_upwards [ho.mem_nhds hc, (hg c hc).continuousAt.norm.eventually
        (gt_mem_nhds hlt)] with z hz hz'
      exact ((hh' z hz).mpr ((hg' z hz).mp (le_of_lt hz'))).trans (hp c hc hlt)
    have he := Complex.eventually_eq_of_isLocalMax_norm
      ((ho.eventually_mem hc).mono (fun z hz => (hh z hz).differentiableAt)) hle
    have hconst := hh.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := h c)) hu hc he
    apply hw
    intro z hz
    rw [← hh' z hz,hconst hz]
    exact (hh' c hc).mpr ((hg' c hc).mp hlt.le)
  have hmin : IsLocalMin (norm ∘ g) a :=
    (ho.eventually_mem ha).mono fun z hz => hga.trans (hl z hz)
  rcases Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    ((ho.eventually_mem ha).mono (fun z hz => (hg z hz).differentiableAt)) hmin with he|he
  · have hconst := hg.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := g a)) hu ha he
    apply hw
    intro z hz
    rw [← hg' z hz,hconst hz]
    exact hga
  · have := hl a ha
    simp [he] at this
    norm_num at this

theorem meets_centers (hm : a ∈ frontier mandelbrotSet) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ c ∈ centers, dist c a < r := by
  by_contra hn
  have ha : ball a r ⊆ centersᶜ := fun c hc he => hn ⟨c,he,hc⟩
  have hb (c : ℂ) (hc : c ∈ ball a r) : ‖c‖ ≤ 3 := by
    have := norm_le_two_of_mem_mandelbrotSet (isClosed_mandelbrotSet.closure_eq.subset hm.1)
    have hca := mem_ball.mp hc
    rw [dist_eq_norm] at hca
    linarith [norm_sub_norm_le c a]
  obtain ⟨F,hd,hf⟩ := root_family hr ha
  have hl := branch_bound hb hf
  obtain ⟨s,g,hs,hg,ht⟩ := TauCeti.montel isOpen_ball hd hl
  have hl' : TauCeti.IsLocallyBoundedOn (fun i => F (s i + 1)) (ball a r) := by
    apply TauCeti.isLocallyBoundedOn_def.mpr
    intro K hK hk
    obtain ⟨C,hC⟩ := TauCeti.isLocallyBoundedOn_def.mp hl K hK hk
    exact ⟨C,fun i => hC (s i + 1)⟩
  obtain ⟨p,h,hp,hh,hu⟩ := TauCeti.montel isOpen_ball (fun i => hd (s i + 1)) hl'
  have ht' := (hs.comp hp).tendsto_atTop
  refine limit_impossible isOpen_ball (convex_ball a r).isPreconnected (mem_ball_self hr) hm
    ((analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hg)
    ((analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hh) ?_ ?_ ?_
  · intro c hc
    exact height_test (limit_height hs.tendsto_atTop (fun n => hf n c hc) (ht.tendsto_at hc))
  · intro c hc
    exact height_test (limit_height (s := fun n => s (p n) + 1)
      ((tendsto_add_atTop_nat 1).comp ht') (fun n => hf n c hc) (hu.tendsto_at hc))
  · intro c hc
    have hne : c ≠ 0 := by
      rintro rfl
      exact ha hc ⟨1,one_pos,by simp [IsPeriodicPt,IsFixedPt,quadraticMap_def]⟩
    exact consecutive ht' hne (fun n => hf n c hc)
      ((ht.tendsto_at hc).comp hp.tendsto_atTop) (hu.tendsto_at hc)

theorem frontier_subset : frontier mandelbrotSet ⊆ closure centers := by
  intro a hm
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨c,hc,hd⟩ := meets_centers hm (lt_min hε one_pos) (min_le_right _ _)
  exact ⟨c,hc,by rw [dist_comm]; exact hd.trans_le (min_le_left _ _)⟩

theorem centers_subset : centers ⊆ componentUnion := by
  rintro c ⟨n,hn,he⟩
  have hc := center_locus (he.minimalPeriod_pos hn) rfl
  exact ⟨_,_,⟨c,hc,rfl⟩,subset_closure (mem_connectedComponentIn hc)⟩

end BoundaryCenters

theorem frontier_component_limit : frontier mandelbrotSet ⊆ closure componentUnion :=
  BoundaryCenters.frontier_subset.trans (closure_mono BoundaryCenters.centers_subset)

end LeanLibrary.Tuning
