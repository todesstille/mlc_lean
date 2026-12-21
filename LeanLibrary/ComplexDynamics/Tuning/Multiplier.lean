module

public import LeanLibrary.ComplexDynamics.Tuning.Neutral
public import LeanLibrary.ComplexDynamics.Tuning.Selection

/-! Hybrid straightening preserves all nonrepelling multipliers, including the irrationally indifferent case. -/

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

open LeanLibrary.PolynomialLikeReturn

theorem analytic_inside (h : TraceOn K f) (hx : K ∈ 𝓝 x) : AnalyticAt ℂ f x := by
  obtain ⟨U,A,hu,hc,hw,_,ht⟩ := h
  let V : Opens ℂ := ⟨interior K,isOpen_interior⟩
  have hi : V ≤ U := interior_subset.trans hu
  have hh : HasWeakConjWirtingerDerivOn volume V f 0 := by
    refine (hw.mono hi).hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show (V : Set ℂ) ⊆ K from interior_subset) ht] with z hz
    simp only [smul_eq_mul,hz,mul_zero,Pi.zero_apply]
  exact (hh.differentiableOn (hc.mono hi)).analyticAt
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hx))

theorem invariant_ball (hf : HasDerivAt f a x) (hx : f x = x) (ha : ‖a‖ < 1)
    (hu : U ∈ 𝓝 x) : ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ MapsTo f (ball x r) (ball x r) := by
  have hb : ∀ᶠ z in 𝓝 x, ‖f z - x‖ ≤ ‖z-x‖ := by
    filter_upwards [hf.isLittleO.bound (sub_pos.mpr ha)] with z hz
    simp only [hx,smul_eq_mul] at hz
    have ht := norm_add_le (f z-x-(z-x)*a) ((z-x)*a)
    rw [sub_add_cancel,norm_mul] at ht
    nlinarith
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hb)
  refine ⟨r,hr,hd.trans inter_subset_left,fun z hz => ?_⟩
  rw [mem_ball,dist_eq_norm]
  exact lt_of_le_of_lt (hd hz).2 (by simpa only [mem_ball,dist_eq_norm] using hz)

theorem hybrid_multiplier (h : PlaneQC H) (ho : ∀ᶠ z in 𝓝[≠] x, ContinuousAt f z)
    (hf : HasDerivAt f a x) (hx : f x = x) (ha : ‖a‖ ≤ 1)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z))
    (hi : ‖a‖ < 1 → AnalyticAt ℂ (⇑H) x) : b = a := by
  rcases ha.eq_or_lt with heq | hlt
  · exact neutral_multiplier h ho hf hx heq hg he
  have hh := (hi hlt).differentiableAt.hasDerivAt
  have hn := (exists_injOn_nhds_iff_deriv_ne_zero (hi hlt)).mp
    ⟨univ,univ_mem,H.injective.injOn⟩
  have hh' : HasDerivAt (⇑H) (deriv (⇑H) x) (f x) := hx.symm ▸ hh
  have he' := (hg.comp x hh).unique ((hh'.comp x hf).congr_of_eventuallyEq (he.mono fun _ hz => hz.symm))
  exact mul_right_cancel₀ hn (he'.trans (mul_comm _ _))

theorem iterates_near (hd : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hx : x ∈ staysIn f D) (n : ℕ) : AnalyticAt ℂ (f^[n]) x := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (hf.analyticAt (hd.mem_nhds (hx n))).comp ih

theorem interior_attracting (hd : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hx : x ∈ staysIn f D) (hn : 0 < n) (he : f^[n] x = x)
    (ha : ‖deriv (f^[n]) x‖ < 1) : staysIn f D ∈ 𝓝 x := by
  have hh : ∀ᶠ z in 𝓝 x, ∀ i ∈ Finset.range n, f^[i] z ∈ D :=
    (eventually_all_finset _).mpr fun i _ =>
      (iterates_near hd hf hx i).continuousAt.preimage_mem_nhds (hd.mem_nhds (hx i))
  obtain ⟨r,hr,hi,hm⟩ := invariant_ball (iterates_near hd hf hx n).differentiableAt.hasDerivAt he ha hh
  refine mem_of_superset (ball_mem_nhds _ hr) fun z hz j => ?_
  have h := hi (hm.iterate (j/n) hz) (j%n) (Finset.mem_range.mpr (Nat.mod_lt j hn))
  rwa [← iterate_mul,← iterate_add_apply,add_comm,Nat.div_add_mod] at h

theorem iterate_conjugacy (hd : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hx : x ∈ staysIn f D)
    (he : ∀ y ∈ staysIn f D, ∀ᶠ z in 𝓝 y, H (f z) = g (H z)) (n : ℕ) :
    ∀ᶠ z in 𝓝 x, H (f^[n] z) = g^[n] (H z) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    have hm : f^[n] x ∈ staysIn f D := fun j => by rw [← iterate_add_apply]; exact hx _
    filter_upwards [ih,(iterates_near hd hf hx n).continuousAt.tendsto.eventually
      (he (f^[n] x) hm)] with z hz ht
    rw [iterate_succ_apply',iterate_succ_apply',ht,hz]

/-- The iterate need not be the first return. The ambient maps need only
be holomorphic at the source orbit and differentiable on the target return. -/
theorem periodic_multiplier (h : PlaneQC H) (ht : TraceOn (staysIn f D) H)
    (hd : IsOpen D) (hf : DifferentiableOn ℂ f D) (hx : x ∈ staysIn f D)
    (he : ∀ y ∈ staysIn f D, ∀ᶠ z in 𝓝 y, H (f z) = g (H z))
    (hn : 0 < n) (hp : f^[n] x = x) (ha : ‖deriv (f^[n]) x‖ ≤ 1)
    (hg : DifferentiableAt ℂ (g^[n]) (H x)) :
    g^[n] (H x) = H x ∧ deriv (g^[n]) (H x) = deriv (f^[n]) x := by
  have hh := iterate_conjugacy hd hf hx he n
  have hm := iterates_near hd hf hx n
  refine ⟨hh.self_of_nhds.symm.trans (congrArg H hp),
    hybrid_multiplier h ?_ hm.differentiableAt.hasDerivAt hp ha hg.hasDerivAt hh
      (fun hlt => analytic_inside ht (interior_attracting hd hf hx hn hp hlt))⟩
  exact (hm.eventually_analyticAt.mono fun _ hz => hz.continuousAt).filter_mono nhdsWithin_le_nhds

theorem realized_multiplier (hq : PolynomialLike f D V)
    (h : Realizes f (staysIn f D) d H) (hx : x ∈ staysIn f D)
    (hn : 0 < n) (hp : f^[n] x = x) (ha : ‖deriv (f^[n]) x‖ ≤ 1) :
    (quadraticMap d)^[n] (H x) = H x ∧ value n (d,H x) = deriv (f^[n]) x := by
  obtain ⟨A,ho,hi,he⟩ := h.topological.conjugates
  exact periodic_multiplier h.plane h.hybrid.trace hq.1.1 hq.2.2.2.2.1 hx
    (fun _ hy => Eventually.mono (ho.mem_nhds (hi hy)) he)
    hn hp ha (((differentiable_quadraticMap d).iterate n) (H x))

open LeanLibrary.CardioidPortrait

theorem fixed_parameter (hq : PolynomialLike f D V)
    (h : Realizes f (staysIn f D) d H) (hx : x ∈ staysIn f D)
    (hp : f x = x) (ht : deriv f x = t) (ha : ‖t‖ ≤ 1) :
    H x = t/2 ∧ d = cardioidParam t := by
  obtain ⟨he,hv⟩ := realized_multiplier hq h hx (n:=1) one_pos hp (ht.symm ▸ ha)
  change (H x)^2 + d = H x at he
  change deriv (quadraticMap d) (H x) = deriv f x at hv
  rw [(hasDerivAt_quadraticMap _ _).deriv,ht] at hv
  have hh : H x = t/2 := by linear_combination hv / 2
  rw [hh] at he
  exact ⟨hh,by unfold cardioidParam; linear_combination he⟩

end LeanLibrary.Tuning
