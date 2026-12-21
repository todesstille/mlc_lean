module

public import LeanLibrary.ComplexDynamics.Tuning.FreeCharts

/-! A local family of normalized extensions. The critical orbits are
tested on a single compact window, including outside the marked locus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a b t z : ℂ} {R r : ℝ} {U : Set ℂ} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet
variable {f e : ℂ → ℂ} {A : Set ℂ}
variable {G H : ℂ ≃ₜ ℂ} {g v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}
variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L : ℂ ≃ₜ ℂ}
variable {n : ℕ} {c : ℂ}
variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}
variable {S W : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn
variable {M : ℂ → ℂ ≃ₜ ℂ}

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {α β : ℝ} {w : ℂ} {m : ℕ}

open LeanLibrary.RepellingDisk LeanLibrary.ClosedReturnMap LeanLibrary.ReturnMembership
open LeanLibrary.BoundaryExtension LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.WindowTransport LeanLibrary.QuadraticContact

open LeanLibrary.ParameterHeight LeanLibrary.CriticalCoordinate LeanLibrary.ParameterContinuity
open LeanLibrary.HighPotential LeanLibrary.HighUniformization LeanLibrary.MandelbrotUniformization
open LeanLibrary.HighRayError LeanLibrary.ParameterRays LeanLibrary.HighSeriesLimit
open LeanLibrary.HighContraction LeanLibrary.HighStability LeanLibrary.HighInjectivity
open LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.NoIsolatedTips
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ExternalApproximants

/-- Track the marked simple preimage of zero before the last quadratic
step. This works even for escaping critical values, so it only needs
the conjugacy on the fixed neighborhood of the central filled set. -/
theorem critical_mark_near (G : Geometry c α β m x y U D V)
    (hc : c ∈ trapped c (m+1) U) (hi : trapped c (m+1) U ⊆ interior W) :
    ∀ᶠ t in 𝓝 c, ∀ {H : ℂ ≃ₜ ℂ} {d : ℂ},
      (∀ z ∈ W, H ((quadraticMap t)^[m+1] z) = quadraticMap d (H z)) → H t = d := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := G.thick.buffer.degree.special
  have hh : z ∈ trapped c (m+1) U := by
    rw [← G.thick.exactSet] at hc ⊢
    rintro (_|j)
    · exact hz
    · rw [iterate_succ_apply,he]
      exact hc j
  have h0 : (quadraticMap c)^[m] z = 0 := by
    rw [iterate_succ_apply'] at he
    simpa [quadraticMap] using he
  obtain ⟨ha,hb⟩ := lift_regular (G.thick.factor.regular z hz)
  have ht : Tendsto (fun t => (t,z)) (𝓝 c) (𝓝 (c,z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hl := ha.continuousAt.tendsto.comp ht
  rw [lift_base] at hl
  filter_upwards [ht.eventually hb,hl.eventually (isOpen_interior.eventually_mem (hi hh))]
    with t ht' hW H d h
  let a := liftAt c m (t,z)
  have hf : (quadraticMap t)^[m] a = 0 := ht'.trans h0
  have hd : deriv ((quadraticMap t)^[m+1]) a = 0 := by
    rw [show (quadraticMap t)^[m+1] = quadraticMap t ∘ (quadraticMap t)^[m] from
      funext (iterate_succ_apply' _ _),deriv_comp _ (differentiable_quadraticMap _ _)
        ((differentiable_quadraticMap _).iterate _ _),deriv_quadraticMap,hf]
    ring
  have hd' := (critical_transfer (φ:=H)
    (((differentiable_quadraticMap t).iterate (m+1)).analyticAt a)
    ((differentiable_quadraticMap d).analyticAt (H a))
    (eventually_of_mem (mem_interior_iff_mem_nhds.mp hW) h)).mpr hd
  rw [deriv_quadraticMap,mul_eq_zero,or_iff_right (by norm_num : (2 : ℂ) ≠ 0)] at hd'
  have hv := h a (interior_subset hW)
  rw [iterate_succ_apply',hf,hd'] at hv
  simpa [quadraticMap] using hv

theorem compact_trap_upper (hk : IsCompact K) (ho : IsOpen W)
    (hi : staysIn ((quadraticMap c)^[n]) K ⊆ W) :
    ∀ᶠ t in 𝓝 c, staysIn ((quadraticMap t)^[n]) K ⊆ W := by
  by_contra hn
  obtain ⟨T,ht,hT⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  choose Z hZ hb using fun i => not_subset.mp (hT i)
  obtain ⟨z,_,s,hs,hz⟩ := hk.tendsto_subseq (x:=Z) fun i => hZ i 0
  apply ho.isClosed_compl.mem_of_tendsto hz (.of_forall fun i => hb (s i))
  apply hi
  intro j
  have hc := joint_power (Y:=fun a => (quadraticMap a)^[n]) (smooth_iterate n).continuous j
  exact hk.isClosed.mem_of_tendsto
    (hc.continuousAt.tendsto.comp ((ht.comp hs.tendsto_atTop).prodMk_nhds hz))
    (.of_forall fun i => hZ (s i) j)

theorem CollarData.window (h : CollarData ((quadraticMap c)^[n]) g K A B U x φ)
    (hH : Realizes ((quadraticMap c)^[n]) K d H) (hd : d ∈ mandelbrotSet)
    (hi : K ⊆ interior W) (hw : W ⊆ interior A \ tsupport φ) :
    ∀ᶠ t in 𝓝 c, ∀ {L : ℂ ≃ₜ ℂ}, EqOn L id (tsupport φ)ᶜ →
      staysIn ((quadraticMap t)^[n]) (L '' A) = staysIn ((quadraticMap t)^[n]) W := by
  have e := h.extension
  have ha : K ⊆ A := h.inside.trans (sdiff_subset.trans interior_subset)
  obtain ⟨he,_⟩ := Extension.chart e hH hd (ha.trans e.encloses)
    ((differentiable_quadraticMap c).iterate n)
  have he' : staysIn ((quadraticMap c)^[n]) (A ∪ tsupport φ) ⊆ interior W := by
    refine Subset.trans ?_ hi
    rw [he]
    exact fun _ hz i => union_subset e.encloses h.support (hz i)
  filter_upwards [compact_trap_upper (e.inner.union h.compact) isOpen_interior he']
    with t ht L hl
  have h₁ : W ⊆ L '' A :=
    fun z hz => ⟨z,interior_subset (hw hz).1,hl (hw hz).2⟩
  have h₂ : L '' A ⊆ A ∪ tsupport φ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hn : L z ∈ tsupport φ
    · exact Or.inr hn
    have hh : L z = z := L.injective (hl hn)
    exact Or.inl (hh.symm ▸ hz)
  refine Subset.antisymm ?_ (fun _ hz i => h₁ (hz i))
  intro z hz i
  exact interior_subset (ht (stays_shift (show z ∈ staysIn ((quadraticMap t)^[n])
    (A ∪ tsupport φ) from fun j => h₂ (hz j)) i))

/-- The extension is holomorphic on the fixed core. Its values on the
other part are fixed in moving coordinates. -/
structure Patch (n : ℕ) (g : ℂ → ℂ) (A B W : Set ℂ) (x : ℂ) (k : ℝ≥0) (R : ℝ)
    (t d : ℂ) (L : ℂ ≃ₜ ℂ) (P : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) : Prop where
  extension : ∃ V, Extension ((quadraticMap t)^[n]) P (L '' A) B V x
  fixed : EqOn L id Bᶜ
  outside : ∀ z ∈ Aᶜ, P (L z) = g z
  inside : EqOn ((quadraticMap t)^[n]) P (L '' A)
  window : W ⊆ L '' A
  exactSet : staysIn ((quadraticMap t)^[n]) (L '' A) = staysIn ((quadraticMap t)^[n]) W
  chart : PrincipalChart ((quadraticMap t)^[n]) P (staysIn ((quadraticMap t)^[n]) W) d x k R H

theorem Patch.on_window (h : Patch n g A B W x k R t d L P H) (z : ℂ) (hz : z ∈ W) :
    H ((quadraticMap t)^[n] z) = quadraticMap d (H z) := by
  rw [h.inside (h.window hz)]
  exact h.chart.1.globalEq z

theorem Patch.unique {P' : ℂ → ℂ} (h : Patch n g A B W x k R t d L P H)
    (h' : Patch n g A B W x k R t b L P' G) : d = b := by
  have he : P = P' := by
    funext z
    obtain ⟨z,rfl⟩ := L.surjective z
    by_cases hz : z ∈ A
    · exact (h.inside (mem_image_of_mem L hz)).symm.trans (h'.inside (mem_image_of_mem L hz))
    exact (h.outside _ hz).trans (h'.outside _ hz).symm
  subst P'
  exact h.chart.1.unique h'.chart.1

theorem CollarData.patches_controlled (h : CollarData ((quadraticMap c)^[n]) g K A B U x φ)
    (hH : Realizes ((quadraticMap c)^[n]) K d H) (hd : d ∈ mandelbrotSet)
    (hi : K ⊆ interior W) (hw : W ⊆ interior A \ tsupport φ) :
    ∃ (k : ℝ≥0) (R : ℝ), k < 1 ∧ ∀ᶠ t in 𝓝 c,
      ∃ (L : ℂ ≃ₜ ℂ) (P : ℂ → ℂ) (b : ℂ) (G : ℂ ≃ₜ ℂ),
        ⇑L = blend φ (liftAt c n) t ∧
        (∀ z ∈ tsupport φ, AnalyticAt ℂ (liftAt c n) (t,z)) ∧
        Patch n g A B W x k R t b L P G ∧
        Piecewise P (first P) (second P) k ∧ B ⊆ closedBall 0 R := by
  have hf a := (differentiable_quadraticMap a).iterate n
  obtain ⟨k,hk,hp⟩ := Extension.pieces h.extension (hf c)
  obtain ⟨R,hR⟩ := h.extension.outer.isBounded.subset_closedBall 0
  have hk' : max k (1/2) < 1 := max_lt hk (by norm_num)
  refine ⟨_,R,hk',?_⟩
  filter_upwards [uniform_lift h.smooth h.compact h.regular,h.window hH hd hi hw]
    with t ht he
  obtain ⟨L,hl,_,hl',hp'⟩ := small_homeo (ht.1)
  obtain ⟨hb,P,V,e,heq⟩ := h.patch hl hl' hp' (fun z hz => ((ht.2 z hz).2))
  have hi' : EqOn L id (tsupport φ)ᶜ := by
    rw [hl]
    exact fun z hz => (blend_outside hz t).eq_of_nhds
  have hb' := h.patch_bound e (hf t) (hf c) heq hi' (by rw [hl]; exact ht.1) hp
  obtain ⟨b,G,hG⟩ := Extension.unrestricted e (hf t) hb' hk' hR
  rw [he hi'] at hG
  exact ⟨L,P,b,G,hl,fun z hz => (ht.2 z hz).1,⟨⟨V,e⟩,hb,heq,e.agrees.mono e.encloses,
    fun z hz => ⟨z,interior_subset (hw hz).1,hi' (hw hz).2⟩,he hi',hG⟩,hb',hR⟩

theorem CollarData.patches (h : CollarData ((quadraticMap c)^[n]) g K A B U x φ)
    (hH : Realizes ((quadraticMap c)^[n]) K d H) (hd : d ∈ mandelbrotSet)
    (hi : K ⊆ interior W) (hw : W ⊆ interior A \ tsupport φ) :
    ∃ (k : ℝ≥0) (R : ℝ), k < 1 ∧ ∀ᶠ t in 𝓝 c,
      ∃ (L : ℂ ≃ₜ ℂ) (P : ℂ → ℂ) (b : ℂ) (G : ℂ ≃ₜ ℂ),
        ⇑L = blend φ (liftAt c n) t ∧
        (∀ z ∈ tsupport φ, AnalyticAt ℂ (liftAt c n) (t,z)) ∧
        Patch n g A B W x k R t b L P G := by
  obtain ⟨k,R,hk,hp⟩ := h.patches_controlled hH hd hi hw
  refine ⟨k,R,hk,?_⟩
  filter_upwards [hp] with t ht
  obtain ⟨L,P,b,G,hl,ha,hg,_⟩ := ht
  exact ⟨L,P,b,G,hl,ha,hg⟩

/-- The parameter of a marked patch detects the connectedness locus
through the marked critical value, without any ray test at the target. -/
theorem Patch.parameter_test (h : Patch n g A B W x k R t d L P H) (hm : H t = d) :
    d ∈ mandelbrotSet ↔ t ∈ staysIn ((quadraticMap t)^[n]) W := by
  have hh : d ∈ filled d ↔ d ∈ mandelbrotSet := by
    rw [mem_mandelbrotSet_iff]
    change d ∈ filled d ↔ 0 ∈ filled d
    simpa [quadraticMap] using filled_iter_iff d 0 1
  rw [← hh,← h.chart.1.chart.topological.filled_image,← hm,H.injective.mem_set_image]

/-- Data of a family over an open set S. Patching along the moving
boundary takes place in dynamical coordinates. The function b is the
straightening parameter, extended to all of S. -/
structure ParameterFamily (α β : ℝ) (m : ℕ) (w : ℂ) (S : Set ℂ)
    (b : ℂ → ℂ) (L H : ℂ → ℂ ≃ₜ ℂ) (P : ℂ → ℂ → ℂ)
    (g : ℂ → ℂ) (A B W : Set ℂ) (x : ℂ) (k : ℝ≥0) (R : ℝ) : Prop where
  domain : IsOpen S
  distortion : k < 1
  nonzero : x ≠ 0
  analytic : ∀ z, DifferentiableOn ℂ (fun t => L t z) S
  patches : ∀ t ∈ S, Patch (m+1) g A B W x k R t (b t) (L t) (P t) (H t)
  mark : ∀ t ∈ S, H t t = b t
  test : ∀ t ∈ S, b t ∈ mandelbrotSet ↔ t ∈ returnLocus α β m w
  agrees : ∀ t ∈ S, t ∈ returnLocus α β m w → StraightensTo α β m w t (b t)

/-- Data used for first-exit comparisons. The common open set J goes
past the seam itself, so an iterate on the seam is allowed. -/
structure MovingSeam (m : ℕ) (c : ℂ) (S : Set ℂ)
    (L : ℂ → ℂ ≃ₜ ℂ) (P : ℂ → ℂ → ℂ) (A W : Set ℂ) : Prop where
  center : c ∈ S
  connected : IsPreconnected S
  exterior : IsPreconnected Aᶜ
  closed : IsClosed A
  core : W ⊆ interior A
  base : ⇑(L c) = id
  small : ∀ t ∈ S, ∀ z, Small (L t) z
  overlap : ∃ J, IsOpen J ∧ A ⊆ J ∧ ∀ t ∈ S, ∀ z ∈ J,
    P t (L t z) = (quadraticMap t)^[m+1] (L t z)

theorem family_with_seam_controlled (hw : WakeData α β m w)
    (hc : c ∈ returnLocus α β m w) (hne : c ≠ w) :
    ∃ S b L H P g A B W x k R, MovingSeam m c S L P A W ∧
      (∀ t ∈ S, Piecewise (P t) (first (P t)) (second (P t)) k ∧ B ⊆ closedBall 0 R) ∧
      ParameterFamily α β m w S b L H P g A B W x k R := by
  obtain ⟨d,hd,hs⟩ := exists_parameter hw hc
  obtain ⟨_,_,y,U,D,V,G,H,hH⟩ := hs.resolve_left fun h => hne h.1
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hcrit := (G.tests hw ho).1.mp hc
  obtain ⟨g,A,B,J,x,φ,h⟩ := regular_collar G.restriction.1
    ((differentiable_quadraticMap c).iterate (m+1))
  have hi : trapped c (m+1) U ⊆ D := by
    rw [← G.thick.exactSet]
    exact fun _ hz => hz 0
  rw [G.thick.exactSet] at h
  obtain ⟨W,hW,hb,hW'⟩ := exists_compact_between (trapped_compact c (m+1) U)
    (G.thick.factor.source.inter (isOpen_interior.sdiff (isClosed_tsupport φ)))
    (subset_inter hi h.inside)
  have hWD := hW'.trans inter_subset_left
  obtain ⟨k,R,hk,hp⟩ := h.patches_controlled hH hd hb (hW'.trans inter_subset_right)
  have hp' := hp.and (uniform_lift h.smooth h.compact h.regular)
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff_ball.mp (hp'.and
    ((fixed_neighborhood_exact G hw ho hW hWD hb).and
    ((fixed_window_test G hw ho hW hWD hb).and ((critical_mark_near G hcrit hb).and
    ((wake_open hw).eventually_mem ho |>.and (eventually_ne_nhds hne))))))
  choose! L P b F hL ha hF hbound using fun t ht => (hf t ht).1.1
  have hm (t) (ht : t ∈ ball c r) : F t t = b t := (hf t ht).2.2.2.1 (hF t ht).on_window
  refine ⟨ball c r,b,L,F,P,g,A,B,W,x,k,R,?_,hbound,isOpen_ball,hk,h.extension.nonzero,
    ?_,hF,hm,fun t ht => ((hF t ht).parameter_test (hm t ht)).trans
      (hf t ht).2.2.1.symm,?_⟩
  · refine ⟨mem_ball_self hr,(isConnected_ball hr).isPreconnected,h.connected,
      h.extension.inner.isClosed,hW'.trans (inter_subset_right.trans sdiff_subset),
      (hL _ (mem_ball_self hr)).trans (blend_base _ _ _),?_,?_⟩
    · intro t ht
      rw [hL t ht]
      exact (hf t ht).1.2.1
    refine ⟨interior A ∪ (J ∩ interior {z | φ z = 1}),isOpen_interior.union
      (h.extension.domain.inter isOpen_interior),?_,?_⟩
    · intro z hz
      by_cases hm : z ∈ interior A
      · exact Or.inl hm
      exact Or.inr ⟨h.extension.encloses hz,mem_interior_iff_mem_nhds.mpr
        (h.edge z ⟨subset_closure hz,hm⟩)⟩
    intro t ht z hz
    by_cases hn : z ∈ A
    · exact ((hF t ht).inside (mem_image_of_mem _ hn)).symm
    obtain ⟨hz',hz''⟩ := hz.resolve_left (fun h => hn (interior_subset h))
    have h₁ : φ z = 1 := interior_subset hz''
    have hs : z ∈ tsupport φ := subset_closure (show z ∈ Function.support φ from ne_zero_of_eq_one h₁)
    rw [(hF t ht).outside _ hn,← h.extension.agrees hz',hL t ht,blend,h₁,one_mul,add_sub_cancel]
    exact ((hf t ht).1.2.2 z hs).2.symm
  · intro z
    have he : EqOn (fun t => L t z) (fun t => blend φ (liftAt c (m+1)) t z) (ball c r) :=
      fun t ht => congrFun (hL t ht) z
    apply DifferentiableOn.congr _ he
    intro t ht
    by_cases hz : z ∈ tsupport φ
    · have ht' := (ha t ht _ hz).differentiableAt
      have hy : DifferentiableAt ℂ (fun a => liftAt c (m+1) (a,z)) t :=
        ht'.comp (f:=fun a : ℂ => (a,z)) t (differentiableAt_id.prodMk (differentiableAt_const z))
      exact ((differentiableAt_const z).add ((hy.sub_const z).const_mul (φ z))).differentiableWithinAt
    have hz' : φ z = 0 := notMem_support.mp fun ha => hz (subset_closure ha)
    simp only [blend,hz',zero_mul,add_zero]
    exact differentiableWithinAt_const _
  intro t ht htr
  obtain ⟨htw,htn⟩ := (hf t ht).2.2.2.2
  obtain ⟨v,E,D',V',M⟩ := milnor_geometry hw ((return_locus_compact hw).2.1 htr).1 htw
  refine Or.inr ⟨htn,htr,v,E,D',V',M,F t,?_⟩
  rw [← (hf t ht).2.1 M]
  exact (hF t ht).chart.1.chart

theorem family_with_seam (hw : WakeData α β m w)
    (hc : c ∈ returnLocus α β m w) (hne : c ≠ w) :
    ∃ S b L H P g A B W x k R, MovingSeam m c S L P A W ∧ ParameterFamily α β m w S b L H P g A B W x k R := by
  obtain ⟨S,b,L,H,P,g,A,B,W,x,k,R,h,_,h'⟩ := family_with_seam_controlled hw hc hne
  exact ⟨S,b,L,H,P,g,A,B,W,x,k,R,h,h'⟩

theorem local_parameter_family (hw : WakeData α β m w)
    (hc : c ∈ returnLocus α β m w) (hne : c ≠ w) :
    ∃ S b L H P g A B W x k R, c ∈ S ∧ ParameterFamily α β m w S b L H P g A B W x k R := by
  obtain ⟨S,b,L,H,P,g,A,B,W,x,k,R,h,h'⟩ := family_with_seam hw hc hne
  exact ⟨S,b,L,H,P,g,A,B,W,x,k,R,h.center,h'⟩

end Variation

end LeanLibrary.Tuning
