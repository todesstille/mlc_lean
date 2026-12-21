module

public import LeanLibrary.ComplexDynamics.Tuning.Invariant
public import LeanLibrary.ComplexDynamics.Tuning.Multiplier

/-! Invariant deformations produce a holomorphic disk in parameter space. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

theorem zero_solution (h : Solution ((0:ℂ) • μ) p H u v) (hp : 2 ≤ p) (hd : Data μ k R) :
    (⇑H) = id := by
  have he : v =ᵐ[volume] 0 := by
    filter_upwards [h.equation] with z hz
    simp [hz]
  apply (h.continuous.ae_eq_iff_eq volume continuous_id).mp
  have h' := (h.representation hp (disk_data hd (by simp : ‖(0:ℂ)‖ ≤ 1))).1
  rwa [cauchyTransform_congr_ae he,cauchyTransform_zero,add_zero] at h'

structure Deformation (c : ℂ) (μ : ℂ → ℂ) (A : ℂ → ℂ ≃ₜ ℂ) : Prop where
  start : (A 0 : ℂ → ℂ) = id
  analytic : ∀ x, DifferentiableOn ℂ (fun t => A t x) (closedBall 0 1)
  data : ∀ t : ℂ, ‖t‖ ≤ 1 → PlaneQC (A t) ∧ (∃ p u v, 2 ≤ p ∧ Solution (t • μ) p (A t) u v) ∧
    Semiconj (centered (A t)) (quadraticMap c) (quadraticMap (centered (A t) c))

theorem deformation (hk : k < 1) (hd : Data μ k R) (hm : Measurable μ)
    (hi : Preserved c μ) : ∃ A, Deformation c μ A := by
  obtain ⟨p,_,_,hp,_,_,_,_,hs⟩ := measurable_riemann_mapping hk
  have hh (t : ℂ) : ∃ F : ℂ ≃ₜ ℂ, ‖t‖ ≤ 1 → ∃ u v, Solution (t • μ) p F u v := by
    by_cases ht : ‖t‖ ≤ 1
    · obtain ⟨F,u,v,h,_⟩ := hs (disk_data hd ht)
      exact ⟨F,fun _ => ⟨u,v,h⟩⟩
    exact ⟨Homeomorph.refl _,fun h => False.elim (ht h)⟩
  choose A ha using hh
  have he (t : ℂ) (ht : ‖t‖ ≤ 1) : ∃ r u v, 2 ≤ r ∧ Solution (t • μ) r (A t) u v := by
    obtain ⟨u,v,h⟩ := ha t ht
    exact ⟨p,u,v,hp.le,h⟩
  obtain ⟨_,_,h⟩ := ha 0 (by simp)
  refine ⟨A,zero_solution h hp.le hd,holomorphic_motion (A:=fun t => ⇑(A t)) hk hd he,?_⟩
  intro t ht
  obtain ⟨_,_,h'⟩ := ha t ht
  exact ⟨plane_of_solution h' (disk_data hd ht) hk hp.le,he t ht,
    (hi.scale t).conjugacy (hm.const_smul t) h' hp.le hk (disk_data hd ht)⟩

theorem disk_constant (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (h : ∀ᶠ z in 𝓝 (0:ℂ), f z = f 0) : f 1 = f 0 := by
  have ha := (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have he : EqOn f (fun _ => f 0) (ball 0 1) :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_ball
      (mem_ball_self one_pos) h
  have hi : (1:ℂ) ∈ closure (ball 0 1) := by simp [closure_ball]
  have : NeBot (𝓝[ball (0:ℂ) 1] 1) := mem_closure_iff_nhdsWithin_neBot.mp hi
  exact tendsto_nhds_unique
    (((hf.continuousOn 1 (by simp)).mono ball_subset_closedBall).tendsto)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hz => (he hz).symm))

variable {A : ℂ → ℂ ≃ₜ ℂ}

def moved (c : ℂ) (A : ℂ → ℂ ≃ₜ ℂ) (t : ℂ) : ℂ := centered (A t) c

theorem Deformation.param (h : Deformation c μ A) :
    DifferentiableOn ℂ (moved c A) (closedBall 0 1) ∧ moved c A 0 = c := by
  refine ⟨(h.analytic c).sub (h.analytic 0),?_⟩
  simp [moved,center_apply,h.start]

theorem Deformation.boundary (h : Deformation c μ A) (hc : c ∈ frontier mandelbrotSet) :
    moved c A 1 = c := by
  have ha := (h.param.1.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  refine Eq.trans (disk_constant h.param.1 ?_) h.param.2
  rcases (ha 0 (mem_ball_self one_pos)).eventually_constant_or_nhds_le_map_nhds with he | ho
  · exact he
  have he : mandelbrotSet ∈ Filter.map (moved c A) (𝓝 0) := by
    apply mem_map.mpr
    apply mem_of_superset (closedBall_mem_nhds _ one_pos)
    intro t ht
    have hc' := hc.1
    rw [isClosed_mandelbrotSet.closure_eq] at hc'
    change centered (A t) c ∈ mandelbrotSet
    exact centered_mem (H:=centered (A t)) hc' (h.data t (mem_closedBall_zero_iff.mp ht)).2.2
      (by simp [center_apply])
  rw [h.param.2] at ho
  exact False.elim (hc.2 (mem_interior_iff_mem_nhds.mpr (ho he)))

theorem period_image (h : Semiconj H f g) (x : ℂ) :
    minimalPeriod g (H x) = minimalPeriod f x := by
  apply Nat.dvd_antisymm
  · have he : IsPeriodicPt g (minimalPeriod f x) (H x) :=
      (h.iterate_right _ x).symm.trans (congrArg H iterate_minimalPeriod)
    exact he.minimalPeriod_dvd
  · have he : IsPeriodicPt f (minimalPeriod g (H x)) x :=
      H.injective ((h.iterate_right _ x).trans iterate_minimalPeriod)
    exact he.minimalPeriod_dvd

theorem Deformation.attractor (h : Deformation c μ A) (ha : Attracts n c x)
    (hz : ∀ᶠ z in 𝓝 x, μ z = 0) (ht : ‖t‖ ≤ 1) :
    mu n (moved c A t) = mu n c := by
  obtain ⟨hq,⟨p,u,v,hp,hs⟩,he⟩ := h.data t ht
  have hf := (differentiable_quadraticMap c).iterate n
  have hi : AnalyticAt ℂ (⇑(centered (A t))) x := by
    obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp hz
    have hv : ∀ᵐ z ∂volume.restrict (ball x r), (t • μ) z = 0 := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z h'
      simp [show μ z = 0 from hi h']
    have hh := analytic_inside (hs.traceOn hp isBounded_ball hv) (ball_mem_nhds _ hr)
    exact hh.sub analyticAt_const
  have hx : (quadraticMap c)^[n] x = x := ha.period ▸ iterate_minimalPeriod
  have hm : value n (moved c A t,centered (A t) x) = value n (c,x) :=
    hybrid_multiplier (center_plane hq) (Eventually.of_forall fun _ => hf.continuous.continuousAt)
      (hf x).hasDerivAt hx ha.attracting.le
      (((differentiable_quadraticMap _).iterate n) _).hasDerivAt
      (Eventually.of_forall (he.iterate_right n)) (fun _ => hi)
  have he' : Attracts n (moved c A t) (centered (A t) x) :=
    ⟨ha.pos,(period_image he x).trans ha.period,by rw [hm]; exact ha.attracting⟩
  rw [mu_eq he',mu_eq ha,hm]

theorem Deformation.hyperbolic (h : Deformation c μ A) (ha : Attracts n c x)
    (hz : ∀ᶠ z in 𝓝 x, μ z = 0) : moved c A 1 = c := by
  have hc : c ∈ locus n := ⟨x,ha⟩
  obtain ⟨F,hF⟩ := uniformization ha.pos hc
  have hi : c ∈ region n c := mem_connectedComponentIn hc
  have ht := (h.param.1.continuousOn 0 (mem_closedBall_self zero_le_one)).continuousAt
    (closedBall_mem_nhds _ one_pos)
  rw [ContinuousAt,h.param.2] at ht
  refine Eq.trans (disk_constant h.param.1 ?_) h.param.2
  filter_upwards [ht.eventually (hF.domain.mem_nhds hi), closedBall_mem_nhds (0:ℂ) one_pos]
    with t ht' ht''
  rw [h.param.2,← hF.left ht',h.attractor ha hz (mem_closedBall_zero_iff.mp ht''),hF.left hi]

end LeanLibrary.Tuning
