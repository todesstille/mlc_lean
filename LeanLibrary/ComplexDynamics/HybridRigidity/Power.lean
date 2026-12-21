module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Limits

/-! Polynomial dynamics in an exterior coordinate, without fixing the rotation at infinity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology Polynomial
open scoped Topology Polynomial
open LeanLibrary.DiskRadical LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.InvertedExterior LeanLibrary.OuterBands
open LeanLibrary.ExteriorCollar LeanLibrary.InvariantScale LeanLibrary.ExteriorRescaling

open Bornology
variable {K : Set ℂ} {P : ℂ[X]} {d : ℕ}

def rim : Filter ℂ := comap norm (𝓝[<] (1:ℝ))
theorem rim_lt : ∀ᶠ z in rim, ‖z‖ < 1 := tendsto_comap self_mem_nhdsWithin
theorem rim_norm : Tendsto norm rim (𝓝 (1:ℝ)) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds
theorem rim_disk : ∀ᶠ z in rim, z ∈ puncturedBall := by
  filter_upwards [rim_lt,rim_norm.eventually (lt_mem_nhds zero_lt_one)] with z hz hp
  exact ⟨mem_ball_zero_iff.mpr hz,norm_pos_iff.mp hp⟩

theorem Exterior.near (E : Exterior K) {U : Set ℂ} (ho : IsOpen U) (hi : K ⊆ U) :
    ∀ᶠ z in rim, E.point z ∈ U := by
  obtain ⟨r,_,ht,h⟩ := E.band ho hi
  filter_upwards [rim_lt,rim_norm.eventually (lt_mem_nhds ht)] with z hz hl using h ⟨hl,hz⟩

theorem near_radius {p : ℂ → Prop} (hp : ∀ᶠ z in rim, p z) :
    ∃ r : ℝ, r < 1 ∧ ∀ z : ℂ, r < ‖z‖ → ‖z‖ < 1 → p z := by
  obtain ⟨r,hr,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (eventually_comap.mp hp)
  exact ⟨r,hr,fun z hl hu => h ⟨hl,hu⟩ z rfl⟩

theorem max_on_rim {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f unitBall)
    (ht : Tendsto (fun z => ‖f z‖) rim (𝓝 1)) (z : ℂ) (hz : z ∈ unitBall) :
    ‖f z‖ ≤ 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨r,hr,h⟩ := near_radius (ht.eventually (gt_mem_nhds hb))
  obtain ⟨R,hh,hR⟩ := exists_between (max_lt hr (mem_ball_zero_iff.mp hz))
  have hp := (norm_nonneg z).trans_lt (max_lt_iff.mp hh).2
  have hs : closure (ball (0:ℂ) R) ⊆ unitBall :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hR)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.mono hs).diffContOnCl ?_ (subset_closure (mem_ball_zero_iff.mpr (max_lt_iff.mp hh).2))
  intro w hw
  rw [frontier_ball _ hp.ne',mem_sphere,dist_zero_right] at hw
  exact (h w (hw.symm ▸ (max_lt_iff.mp hh).1) (hw.symm ▸ hR)).le

theorem circle_quotient {f : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hd : DifferentiableOn ℂ f puncturedBall) (hn : ∀ z ∈ puncturedBall, f z ≠ 0)
    (ht : Tendsto f (𝓝[≠] 0) (𝓝 a)) (hb : Tendsto (fun z => ‖f z‖) rim (𝓝 1)) :
    ‖a‖ = 1 ∧ ∀ z ∈ puncturedBall, f z = a := by
  let g := update f 0 a
  have he (z : ℂ) (hz : z ∈ puncturedBall) : g z = f z := update_of_ne (disk_ne hz) _ _
  have hg : DifferentiableOn ℂ g unitBall :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 one_pos)).mp
      ⟨hd.congr he, continuousAt_update_same.mpr ht⟩
  have h0 : g 0 = a := update_self _ _ _
  have hm : Tendsto (fun z => ‖g z‖) rim (𝓝 1) :=
    hb.congr' (rim_disk.mono fun z hz => congrArg norm (he z hz).symm)
  have hi : DifferentiableOn ℂ (fun z => (g z)⁻¹) unitBall := by
    apply hg.inv
    intro z hz
    by_cases h : z = 0
    · rwa [h,h0]
    · rw [he z ⟨hz,h⟩]
      exact hn z ⟨hz,h⟩
  have ht' : Tendsto (fun z => ‖(g z)⁻¹‖) rim (𝓝 1) := by
    simpa only [norm_inv,inv_one,Pi.inv_def] using hm.inv₀ one_ne_zero
  have hu : (0:ℂ) ∈ unitBall := mem_ball_self one_pos
  have hl := max_on_rim hi ht' 0 hu
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr (h0 ▸ ha : g 0 ≠ 0))] at hl
  have hv := max_on_rim hg hm
  have hn0 := le_antisymm (hv 0 hu) hl
  refine ⟨h0 ▸ hn0,fun z hz => ?_⟩
  have hs := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) (1:ℝ)).isPreconnected isOpen_ball hg hu
    (fun z hz => (hv z hz).trans_eq hn0.symm)
  exact (he z hz).symm.trans ((hs hz.1).trans h0)

theorem eval_mem (P : ℂ[X]) (x : ℂ) :
    P.eval x ∈ P.filledJuliaSet ↔ x ∈ P.filledJuliaSet := by
  change x ∈ (P.eval ⁻¹' P.filledJuliaSet) ↔ _
  rw [preimage_filledJuliaSet]

theorem leading_limit (hd : 2 ≤ P.natDegree) :
    Tendsto (fun x : ℂ => P.eval x / x ^ P.natDegree)
      (cobounded ℂ) (𝓝 P.leadingCoeff) := by
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => by simp [h] at hd
  have he := (Asymptotics.isEquivalent_iff_tendsto_one (u := P.eval)
    (v := fun x => P.leadingCoeff * x ^ P.natDegree)
    ((eventually_ne_cobounded (0:ℂ)).mono fun x hx => mul_ne_zero hl
      (pow_ne_zero _ hx))).mp isEquivalent_cobounded_leading_monomial
  simpa only [Pi.div_def,div_mul_eq_div_div_swap,div_mul_cancel₀ _ hl,one_mul] using
    he.mul_const P.leadingCoeff

/-- The power law only needs complete invariance of the compact set. -/
theorem Exterior.power_invariant (E : Exterior K) (hiK : ∀ x, P.eval x ∈ K ↔ x ∈ K)
    (hd : 2 ≤ d) (he : P.natDegree = d) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ puncturedBall, E.coord (P.eval (E.point z)) = a*z^d := by
  subst d
  let F (z : ℂ) := E.coord (P.eval (E.point z))
  have hx (z : ℂ) (hz : z ∈ puncturedBall) : P.eval (E.point z) ∈ Kᶜ :=
    mt (hiK _).mp (E.out hz).1
  have hy (z : ℂ) (hz : z ∈ puncturedBall) : F z ∈ puncturedBall := (E.back (hx z hz)).1
  have hu : Tendsto (fun z => ‖F z‖) rim (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr =>
      rim_disk.mono (fun z hz => (disk_lt (hy z hz)).trans hr)⟩
    obtain ⟨U,ho,hi,hl⟩ := E.edge hr
    have hm := E.near (ho.preimage P.continuous) (fun x h => hi ((hiK x).mpr h))
    filter_upwards [rim_disk,hm] with z hz hm' using hl _ hm' (hx z hz)
  let f (z : ℂ) := F z / z^P.natDegree
  have h1 : DifferentiableOn ℂ f puncturedBall := by
    intro z hz
    exact (((E.coordA _ (hx z hz)).differentiableAt.comp z
      ((P.differentiable _).comp z (E.pointA z hz).differentiableAt)).div
      (differentiableAt_id.pow _) (pow_ne_zero _ (disk_ne hz))).differentiableWithinAt
  have h2 (z : ℂ) (hz : z ∈ puncturedBall) : f z ≠ 0 :=
    div_ne_zero (disk_ne (hy z hz)) (pow_ne_zero _ (disk_ne hz))
  have h3 : Tendsto (fun z => ‖f z‖) rim (𝓝 1) := by
    simpa only [f,norm_div,norm_pow,Pi.div_def,one_pow,div_one,Pi.pow_apply] using
      hu.div (rim_norm.pow P.natDegree) (by simp)
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => by simp [h] at hd
  have hP : Tendsto (fun z => P.eval (E.point z)) (𝓝[≠] 0) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (P.tendsto_norm_atTop
      (natDegree_pos_iff_degree_pos.mp (by omega)) (tendsto_norm_atTop_iff_cobounded.mpr E.point_inf))
  have hn := E.residue
  have hden := mul_ne_zero hl (pow_ne_zero P.natDegree hn)
  have he := (E.asymptotic.comp hP).div (((leading_limit hd).comp E.point_inf).mul
    (((E.pole 0 (mem_ball_self one_pos)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).pow P.natDegree)) hden
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 (E.num 0 / (P.leadingCoeff * E.num 0 ^ P.natDegree))) := by
    refine he.congr' ?_
    filter_upwards [disk_event,E.point_inf.eventually (eventually_ne_cobounded 0),
      hP.eventually (eventually_ne_cobounded 0)] with z hz hn' hp
    simp only [comp_apply,Pi.div_apply,E.identity hz,f,F,mul_pow]
    have hnz := disk_ne hz
    field_simp
  obtain ⟨ha,h⟩ := circle_quotient (div_ne_zero hn hden) h1 h2 ht h3
  exact ⟨_,ha,fun z hz => (div_eq_iff (pow_ne_zero _ (disk_ne hz))).mp (h z hz)⟩

/-- Böttcher's equation for an arbitrary exterior Riemann map. -/
theorem Exterior.power (E : Exterior P.filledJuliaSet) (hd : 2 ≤ d) (he : P.natDegree = d) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ puncturedBall, E.coord (P.eval (E.point z)) = a*z^d :=
  E.power_invariant (eval_mem P) hd he

end LeanLibrary.HybridRigidity
