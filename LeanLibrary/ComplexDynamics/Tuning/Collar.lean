module

public import LeanLibrary.ComplexDynamics.Tuning.Uniform

/-! One distortion bound and one support disk for a family of escaping extensions. -/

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

open Polynomial LeanLibrary.MarkedStraightening
variable {Y : ℂ → ℂ → ℂ}

open LeanLibrary.PolynomialLikeReturn
variable {Z : ℂ → ℂ → ℂ} {A B : Set ℂ}

theorem slice_smooth (h : ContDiff ℝ 1 (uncurry Z)) (a : ℂ) : ContDiff ℝ 1 (Z a) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem slice_continuous (h : ContDiff ℝ 1 (uncurry Z)) :
    Continuous (fun w : ℂ × ℂ => first (Z w.1) w.2) ∧
    Continuous (fun w : ℂ × ℂ => second (Z w.1) w.2) := by
  have hh : ContDiff ℝ 1 (uncurry (fun w : ℂ × ℂ => Z w.1)) :=
    h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have he : Continuous (fun w : ℂ × ℂ => fderiv ℝ (Z w.1) w.2) :=
    Continuous.fderiv (f:=fun w : ℂ × ℂ => Z w.1) hh continuous_snd le_rfl
  constructor
  · simp only [first,wirtingerDeriv_apply]
    fun_prop
  · simp only [second,conjWirtingerDeriv_apply]
    fun_prop

theorem uniform_collar (h : ContDiff ℝ 1 (uncurry Z)) (hK : IsCompact K)
    (hj : ∀ z ∈ K, 0 < (fderiv ℝ (Z c) z).det)
    (ho : ∀ a z, z ∉ K → DifferentiableAt ℂ (Z a) z) :
    ∃ k : ℝ≥0, k < 1 ∧ ∀ᶠ a in 𝓝 c, Piecewise (Z a) (first (Z a)) (second (Z a)) k := by
  obtain ⟨k,hk,hb⟩ := smooth_piecewise (slice_smooth h c) hK hj (ho c)
  obtain ⟨k',hl,hr⟩ := exists_between hk
  let S := {w : ℂ × ℂ | ‖second (Z w.1) w.2‖ < (k':ℝ) * ‖first (Z w.1) w.2‖}
  have hs : IsOpen S := isOpen_lt (slice_continuous h).2.norm
    (continuous_const.mul (slice_continuous h).1.norm)
  have hi : {c} ×ˢ K ⊆ S := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    obtain rfl : a = c := ha
    exact (hb.bound z).trans_lt (mul_lt_mul_of_pos_right (show (k:ℝ) < k' from hl)
      ((norm_nonneg _).trans_lt (parts_lt (hj z hz))))
  obtain ⟨V,W,hv,_,hc,hw,hi⟩ := generalized_tube_lemma isCompact_singleton hK hs hi
  refine ⟨k',hr,?_⟩
  filter_upwards [hv.mem_nhds (hc (mem_singleton _))] with a ha
  have he (z) (hz : z ∈ K) : ‖second (Z a) z‖ < (k':ℝ) * ‖first (Z a) z‖ :=
    hi (show (a,z) ∈ V ×ˢ W from ⟨ha,hw hz⟩)
  have hpos (z) (hz : z ∈ K) : 0 < (fderiv ℝ (Z a) z).det := by
    have hh := (he z hz).trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (show (k':ℝ) ≤ 1 from hr.le))
    rw [fderiv_eq_wirtingerPartsCLM,wirtinger_det]
    exact sub_pos.mpr (pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : 2 ≠ 0))
  obtain ⟨_,_,hd⟩ := smooth_piecewise (slice_smooth h a) hK hpos (ho a)
  refine ⟨hd.continuous,hd.first,hd.second,fun z => ?_,hd.regular⟩
  by_cases hz : z ∈ K
  · exact (he z hz).le
  rw [second_zero (ho a z hz),norm_zero]
  exact mul_nonneg k'.coe_nonneg (norm_nonneg _)

/-- The extension is holomorphic near the compact core A and outside B.
Every point outside A goes straight into the escaping region. -/
structure Extension (f g : ℂ → ℂ) (A B U : Set ℂ) (x : ℂ) : Prop where
  inner : IsCompact A
  outer : IsCompact B
  domain : IsOpen U
  encloses : A ⊆ U
  contained : U ⊆ B
  agrees : EqOn f g U
  smooth : ContDiff ℝ 1 g
  exit : MapsTo g Aᶜ Bᶜ
  escape : ∀ z ∈ Bᶜ, Tendsto (fun n : ℕ => g^[n] z) atTop (cobounded ℂ)
  analytic : ∀ z ∈ Bᶜ, DifferentiableAt ℂ g z
  positive : ∀ z ∈ Aᶜ, 0 < (fderiv ℝ g z).det
  leading : Leading g 2 x
  nonzero : x ≠ 0

theorem tubular_extension (h : QuadraticLike f D V) :
    ∃ g A B x, ∃ (X : Exterior A) (s : ℝ), s < 1 ∧ Extension f g A B (tube X s) x ∧ staysIn f D ⊆ A := by
  obtain ⟨y,hy,hF⟩ := quadratic_fiber h
  obtain ⟨A,B,e,⟨X⟩,⟨Y⟩⟩ := exists_presentation h.1 hy hF le_rfl
  obtain ⟨q,t,he,hc⟩ := e.prepare (by decide) X Y
  obtain ⟨s,G,b,hm⟩ := hc.model (by decide)
  have he' := hm.escapes he
  refine ⟨glue X Y f G,A,B,_,X,s,hm.below,⟨X.compact,Y.compact,he'.domain,mem_tube X s,
    fun z hz => he.target fun hn => hm.lt.trans (hz hn),hm.agrees_on,
    hm.smooth_glue he e.domain e.holomorphic,?_,he'.escape,fun _ hz => hm.exterior_analytic he hz,
    fun _ hz => hm.positive_glue hz,hm.leading (by decide),
    div_ne_zero Y.residue (mul_ne_zero (pow_ne_zero _ X.residue) hm.nonzero)⟩,?_⟩
  · intro z hz
    rw [(glue_outer X Y f G hz).eq_of_nhds]
    exact (Y.out (hm.maps (X.back hz).1)).1
  · intro z hz
    exact (e.exact_preimage _ (hz 0)).mp (e.outer (hz 1))

theorem base_extension (h : QuadraticLike f D V) :
    ∃ g A B U x, Extension f g A B U x ∧ staysIn f D ⊆ A := by
  obtain ⟨g,A,B,x,X,s,_,e,hk⟩ := tubular_extension h
  exact ⟨g,A,B,tube X s,x,e,hk⟩

theorem Extension.perturb (e : Extension (Y c) g A B U x)
    (hy : ContDiff ℝ 1 (uncurry Y)) :
    ∃ (Z : ℂ → ℂ → ℂ) (W : Set ℂ), ContDiff ℝ 1 (uncurry Z) ∧ Z c = g ∧
      IsOpen W ∧ A ⊆ W ∧ W ⊆ B ∧ ∀ a, EqOn (Y a) (Z a) W ∧
        ∀ z ∈ Bᶜ, Z a =ᶠ[𝓝 z] g := by
  obtain ⟨ψ,hψ,_,ha,_,hs⟩ := e.inner.exists_contDiff_cutoff_eventuallyEq_one e.domain e.encloses
  let Z := fun a z => g z + ψ z • (Y a z - Y c z)
  let W := U ∩ interior {z | ψ z = 1}
  have hw : A ⊆ W := fun z hz => ⟨e.encloses hz,mem_interior_iff_mem_nhds.mpr (ha z hz)⟩
  refine ⟨Z,W,?_,funext fun z => by simp [Z],e.domain.inter isOpen_interior,hw,
    inter_subset_left.trans e.contained,fun a => ⟨?_,?_⟩⟩
  · have hh : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    exact (e.smooth.comp contDiff_snd).add ((hh.comp contDiff_snd).smul
      (hy.sub ((slice_smooth hy c).comp contDiff_snd)))
  · intro z hz
    have hh : ψ z = 1 := interior_subset hz.2
    simp [Z,hh,← e.agrees hz.1]
  · intro z hz
    filter_upwards [e.outer.isClosed.isOpen_compl.eventually_mem hz] with y hy'
    have h0 : ψ y = 0 := notMem_support.mp fun h => hy' (e.contained (hs (subset_closure h)))
    simp [Z,h0]

/-- A single fixed quadratic-like restriction gives a common domain for
nearby parameters. The only required input about their own hybrid
charts is that the small filled sets fit inside this domain. -/
theorem stable_extension (h : QuadraticLike (Y c) D V)
    (hy : ContDiff ℝ 1 (uncurry Y)) (hd : ∀ a, Differentiable ℂ (Y a)) :
    ∃ (W : Set ℂ) (k : ℝ≥0) (R : ℝ), IsOpen W ∧ staysIn (Y c) D ⊆ W ∧ k < 1 ∧
      ∀ᶠ a in 𝓝 c, ∀ {K d H}, Realizes (Y a) K d H → d ∈ mandelbrotSet →
        K ⊆ W → BoundedChart (Y a) W d k R := by
  obtain ⟨g,A,B,U,x,e,hK⟩ := base_extension h
  obtain ⟨Z,W,hZ,hz,hw,ha,hb,he⟩ := e.perturb hy
  have hc := e.outer.diff hw
  have ht (a z) (h : z ∉ B \ W) : DifferentiableAt ℂ (Z a) z := by
    by_cases hh : z ∈ W
    · exact (hd a z).congr_of_eventuallyEq
        ((he a).1.symm.eventuallyEq_of_mem (hw.mem_nhds hh))
    have hu : z ∈ Bᶜ := fun h' => h ⟨h',hh⟩
    exact (e.analytic z hu).congr_of_eventuallyEq ((he a).2 z hu)
  obtain ⟨k,hk,hp⟩ := uniform_collar (c:=c) hZ hc
    (by rw [hz]; exact fun z h => e.positive z (fun h' => h.2 (ha h'))) ht
  have hs : ∀ᶠ a in 𝓝 c, MapsTo (Z a) (B \ W) Bᶜ :=
    persist_compact (Y:=Z) hZ.continuous hc e.outer.isClosed.isOpen_compl (by
      rw [hz]; exact fun z h => e.exit (show z ∈ Aᶜ from fun h' => h.2 (ha h')))
  obtain ⟨R,hr⟩ := e.outer.isBounded.subset_ball 0
  refine ⟨W,k,R,hw,hK.trans ha,hk,?_⟩
  filter_upwards [hp,hs] with a hp hs K d H hH hd' hi
  have hg : EqOn (Z a) g Bᶜ := fun z h => ((he a).2 z h).eq_of_nhds
  have hB : MapsTo g Bᶜ Bᶜ := e.exit.mono_left (compl_subset_compl.mpr (ha.trans hb))
  have ho : Escape (Y a) (Z a) W Bᶜ := by
    refine ⟨hw,e.outer.isBounded.subset hb,(he a).1,by simpa using e.outer.isBounded,
      ?_,fun z hz => by rw [hg hz]; exact hB hz,?_⟩
    · intro z hz
      by_cases h : z ∈ B
      · exact hs ⟨h,hz⟩
      rw [hg h]
      exact hB h
    · intro z hz
      refine (e.escape z hz).congr' (.of_forall fun i => ?_)
      change g^[i] z = (Z a)^[i] z
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',← ih,hg (hB.iterate i hz)]
  have hl : Leading (Z a) 2 x := by
    refine e.leading.congr' ?_
    filter_upwards [isBounded_def.mp e.outer.isBounded] with z h
    simp [hg h]
  refine bounded_of_escape hH hd' hi ho hp hk (fun z hz => second_zero (ht a z ?_))
    (fun z hz => second_zero (ht a z ?_)) (by simpa using hr.trans ball_subset_closedBall)
    hl e.nonzero
  · exact fun h => h.2 hz
  · exact fun h => hz h.1

end LeanLibrary.Tuning
