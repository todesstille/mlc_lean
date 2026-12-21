module

public import LeanLibrary.ComplexDynamics.Tuning.TreeComposition

/-! Reverse transport of nonrepelling multipliers and exact periods in a marked return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.MarkedStraightening LeanLibrary.PhaseCoincidence
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary

theorem phase_divides (h : PhaseCycle c K (m+1) x)
    (hz : z ∈ K) (hn : z ≠ x) (hp : (quadraticMap c)^[n] z = z) : m+1 ∣ n := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  by_contra he
  have hi : MapsTo ((quadraticMap c)^[m+1]) K K := image_subset_iff.mp h.onto.subset
  apply hn
  apply h.initial _ (Nat.pos_of_ne_zero he) (Nat.mod_lt n (Nat.succ_pos m))
  exact ⟨hz,_,hi.iterate (n/(m+1)) hz,by rw [← iterate_mul,← iterate_add_apply,Nat.mod_add_div,hp]⟩

theorem pull_multiplier (hH : Surgery.Realizes f K d H) (hf : Differentiable ℂ f)
    (hi : MapsTo f K K) (hz : z ∈ K) (hn : 0 < n)
    (hp : minimalPeriod (quadraticMap d) (H z) = n)
    (hv : value n (d,H z) = t) (ht : ‖t‖ ≤ 1) :
    f^[n] z = z ∧ deriv (f^[n]) z = t := by
  have h := hH.topological
  have hd := ((differentiable_quadraticMap d).iterate n)
  have he : (quadraticMap d)^[n] (H z) = H z := hp ▸ iterate_minimalPeriod
  obtain ⟨A,ho,ha,hg⟩ := conjugate_power h hf.continuous hi n
  have hh : ∀ᶠ u in 𝓝 (H z), H.symm ((quadraticMap d)^[n] u) = f^[n] (H.symm u) := by
    have hu := H.symm.continuous.tendsto (H z)
    rw [H.symm_apply_apply] at hu
    filter_upwards [hu.eventually (ho.mem_nhds (ha hz))] with u hu
    have he := hg _ hu
    rw [H.apply_symm_apply] at he
    rw [← he,H.symm_apply_apply]
  refine ⟨H.injective ((hg z (ha hz)).trans he),?_⟩
  have hk := (hd (H z)).hasDerivAt
  change deriv ((quadraticMap d)^[n]) (H z) = t at hv
  rw [hv] at hk
  have hu := hybrid_multiplier (inverse_plane hH.plane)
    (Eventually.of_forall fun u => (hd u).continuousAt) hk he ht
    ((hf.iterate n) _).hasDerivAt hh
  rw [H.symm_apply_apply] at hu
  apply hu
  intro hat
  have hb : Attracts n d (H z) := ⟨hn,hp,by unfold value; rwa [hv]⟩
  obtain ⟨V,hV,_,hsub,_⟩ := common_trap (c:=0) (Y:=fun _ => f)
    (hf.continuous.comp continuous_snd) h hb isOpen_univ (subset_univ _)
  rw [H.symm_apply_apply] at hV
  exact inverse_analytic (analytic_inside hH.hybrid.trace (mem_of_superset hV hsub))

theorem pull_cycle (M : Geometry c α β m x y U D V)
    (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D) d H)
    (hn : 0 < n) (ht : t ∈ closedDisk) (hr : LeanLibrary.ClosedComponents.Realizes n d t) :
    LeanLibrary.ClosedComponents.Realizes ((m+1)*n) c t := by
  obtain ⟨z,hp,hv⟩ := hr
  obtain ⟨u,hu,rfl⟩ := hH.topological.filled_image.symm.subset
    (cycle_filled hn (show IsPeriodicPt _ n z from hp ▸ iterate_minimalPeriod))
  have hs := M.filled_set.2.2.1
  have hi := image_subset_iff.mp hs.onto.subset
  have hf := (differentiable_quadraticMap c).iterate (m+1)
  obtain ⟨he,hv'⟩ := pull_multiplier hH hf hi hu hn hp hv (disk_norm ht)
  have hne : u ≠ x := by
    rintro rfl
    have hd := (HasDerivAt.iterate u (hf u).hasDerivAt hs.fixed n).deriv
    have hm := disk_norm ht
    rw [← hv',hd,norm_pow] at hm
    exact hm.not_gt (one_lt_pow₀ M.repels hn.ne')
  have hd := phase_divides hs hu hne (isPeriodicPt_minimalPeriod _ _).eq
  have hq := divided_period hH.topological hi (Nat.succ_pos _) hu rfl hd
  refine ⟨u,?_,?_⟩
  · rw [← hp,hq,Nat.mul_div_cancel' hd]
  · unfold value
    rw [iterate_mul]
    exact hv'

theorem StraightensTo.lift_label (h : StraightensTo α β m w c d) (hc : c ≠ w)
    (hn : 0 < n) (ht : t ∈ closedDisk) (hr : LeanLibrary.ClosedComponents.Realizes n d t) :
    LeanLibrary.ClosedComponents.Realizes ((m+1)*n) c t := by
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := h.resolve_left fun he => hc he.1
  rw [← M.thick.exactSet] at hH
  exact pull_cycle M hH hn ht hr

/-- At the cusp the only fixed point has multiplier one, which
contradicts the repelling marked vertex of any nonroot return. -/
theorem StraightensTo.cusp (h : StraightensTo α β m w c d) :
    d = 1/4 ↔ c = w := by
  refine ⟨?_,fun he => (h.resolve_right fun k => k.1 he).2⟩
  rintro rfl
  by_contra hn
  obtain ⟨_,_,_,_,_,_,M,H,hH⟩ := h.resolve_left fun he => hn he.1
  rw [← M.thick.exactSet] at hH
  have hs := M.filled_set.2.2.1
  obtain ⟨_,_,hi,he⟩ := hH.topological.conjugates
  have hv := he _ (hi hs.vertex)
  rw [hs.fixed] at hv
  have ht : H (wakeMark α c) = 1/2 := by
    change H (wakeMark α c) = (H (wakeMark α c))^2 + 1/4 at hv
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -hv))
  have hp := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt (quadraticMap (1/4))
    (H (wakeMark α c)) from hv.symm)
  have hval : value 1 (1/4,H (wakeMark α c)) = 1 := by
    change deriv (quadraticMap (1/4)) _ = 1
    rw [deriv_quadraticMap,ht]
    norm_num
  have hder := (pull_multiplier hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp hs.onto.subset) hs.vertex one_pos hp hval (by simp)).2
  rw [iterate_one] at hder
  exact M.repels.ne (by rw [hder,norm_one])

theorem parameter_cusp_iff (hw : WakeData α β m w) (c : returnLocus α β m w) :
    (parameter hw c : ℂ) = 1/4 ↔ (c : ℂ) = w := (parameter_spec hw c).cusp

end LeanLibrary.Tuning
