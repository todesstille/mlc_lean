module

public import LeanLibrary.ComplexDynamics.Tuning.NoEarlyMerge
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-! Detect a critical ray by a finite cut in the parameter plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.FiniteClusterLimit LeanLibrary.RationalLanding
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ParameterRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions
open LeanLibrary.ParabolicRayLimit LeanLibrary.PeriodicParameterLanding LeanLibrary.HighRayLevels
open LeanLibrary.FreeLanding LeanLibrary.RayNormalFamily LeanLibrary.FreeComponents
open LeanLibrary.CompleteRays LeanLibrary.RayAgreement LeanLibrary.FiniteRayCuts LeanLibrary.RaySheet
open LeanLibrary.CanonicalRays LeanLibrary.RayReturn LeanLibrary.ClosedRay LeanLibrary.PeriodicDirections
open LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization LeanLibrary.MandelbrotConnected

open LeanLibrary.MovingRayTurn LeanLibrary.PeriodicLanding LeanLibrary.CriticalCoordinate

open LeanLibrary.HyperbolicComponents

namespace CriticalRay

variable {A : Set ℂ} {c d u v x : ℂ} {i j p : ℕ} {t : ℕ → ℝ}

theorem normal_sample (h : FiniteCuts A) (hu : u ∈ A) (ht : TimeSample t) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoLocallyUniformlyOn
      (fun i => sampleRay u t (s i)) (fun d => freeTip d u) atTop (freeParameters A) := by
  obtain ⟨s,g,hs,_,hg⟩ := TauCeti.montel (show IsOpen (freeParameters A) from isOpen_interior)
    (F := sampleRay u t) (fun i => (full_analytic h.system hu (ht.positive i)).differentiableOn)
    (sample_local_bound h.system hu ht)
  refine ⟨s,hs,hg.congr_right ?_⟩
  intro d hd
  have hh : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.limit,.of_forall ht.positive⟩
  exact tendsto_nhds_unique (hg.tendsto_at hd) ((full_lands h hu hd).comp (hh.comp hs.tendsto_atTop))

theorem avoids_value (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A)
    {s : ℝ} (hs : 0 < s) : fullRay c u s ≠ c := by
  intro he
  obtain ⟨hp,_,hi,_⟩ := full_data h.system hc hu hs
  rw [he] at hp
  have ht : potential c 0 < s := by
    change parameterHeight c = s at hp
    linarith [(critical_height c).1]
  exact (interior_subset hc) _ hu s hs
    (upper_identifies_parameter (h.system.1 _ hu) ht ((hi ht).symm.trans he))

/-- Hurwitz on a whole component of the slit plane rules out a
critical landing off the finite set of parameter tips. -/
theorem avoids_tip (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A) :
    freeTip c u ≠ c := by
  obtain ⟨s,hs,hl⟩ := normal_sample h hu sample_thin
  have hi : freePart A c ⊆ freeParameters A := connectedComponentIn_subset _ _
  have hid : TendstoLocallyUniformlyOn (fun _ : ℕ => id) (id : ℂ → ℂ) atTop (freePart A c) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro V hV
    exact .of_forall fun _ _ _ => refl_mem_uniformity hV
  have hr := (hl.mono hi).sub hid
  rcases TauCeti.hurwitz (free_part_open hc) isPreconnected_connectedComponentIn
    (Eventually.of_forall (fun n => ((full_analytic h.system hu
      (sample_thin.positive (s n))).differentiableOn.mono hi).sub differentiableOn_id)) hr
      (Frequently.of_forall fun n d hd => sub_ne_zero.mpr
        (avoids_value h hu (hi hd) (sample_thin.positive (s n)))) with hn|hz
  · exact sub_ne_zero.mp (hn c (mem_connectedComponentIn hc))
  obtain ⟨d,hd,he⟩ := part_escapes h hc
  have h0 : freeTip d u = d := sub_eq_zero.mp (hz d hd)
  have ht := hl.tendsto_at (hi hd)
  rw [h0] at ht
  have hm := (continuous_green_pair.tendsto (d,d)).comp (tendsto_const_nhds.prodMk_nhds ht)
  have hh : parameterHeight d = 0 := tendsto_nhds_unique hm
    ((sample_thin.limit.comp hs.tendsto_atTop).congr fun i =>
      (full_data h.system (hi hd) hu (sample_thin.positive _)).1.symm)
  exact (he ((radius_iff d).mp (by
    rw [basinRadius,Real.exp_eq_one_iff,neg_eq_zero]
    linarith [(critical_height d).1]))).elim

theorem critical_in_cut (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ mandelbrotSet)
    (hl : landsAt c u c) : c ∈ rayTips A := by
  by_contra hn
  have he := (free_inside h hc).mpr hn
  exact avoids_tip h hu he (landing_unique (free_lands_inside h hu he hc) hl)

/-- A cluster off the forward cuts forces the doubled dynamical ray
to land at the image of the critical value. -/
theorem forward_cluster (h : FiniteCuts A) (hu : ‖u‖ = 1) (hv : u^2 ∈ A)
    (hz : c ∈ endPoints (parameterRay u)) (hc : c ∈ freeParameters A) :
    landsAt c (u^2) (quadraticMap c c) := by
  obtain ⟨t,hpos,ht,hx⟩ := sample_endpoint hz
  have ht' : Tendsto (fun n => 2*t n) atTop (𝓝 0) := by simpa using ht.const_mul (2:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht'.eventually (gt_mem_nhds zero_lt_one))
  have hh : TimeSample (fun n => 2*t (n+N)) :=
    ⟨fun n => mul_pos (by norm_num) (hpos _), fun n => (hN _ (by omega : N ≤ n+N)).le,
      ht'.comp (tendsto_add_atTop_nat N)⟩
  obtain ⟨s,hs,hl⟩ := normal_sample h hv hh
  let b := fun i => parameterRay u (t (s i + N))
  have hb : Tendsto b atTop (𝓝 c) := hx.comp ((tendsto_add_atTop_nat N).comp hs.tendsto_atTop)
  have ho : IsOpen (freeParameters A) := isOpen_interior
  have hb' : Tendsto b atTop (𝓝[freeParameters A] c) := by rwa [ho.nhdsWithin_eq hc]
  have hr := hl.tendsto_comp ((free_analytic h hv).continuousOn c hc) hc hb'
  have hf : Tendsto (fun i => quadraticMap (b i) (b i)) atTop (𝓝 (quadraticMap c c)) := by
    simp only [quadraticMap_def]
    exact (hb.pow 2).add hb
  have he : freeTip c (u^2) = quadraticMap c c := by
    apply tendsto_nhds_unique _ hf
    apply hr.congr'
    filter_upwards [hb.eventually (ho.mem_nhds hc)] with i hi
    have ht0 := hpos (s i + N)
    obtain ⟨ht1,he⟩ := critical_on_ray hu ht0
    change fullRay (b i) (u^2) (2 * t (s i + N)) = _
    rw [(full_data h.system hi hv (by positivity : 0 < 2*t (s i + N))).2.2.1
      (show potential (parameterRay u (t (s i + N))) 0 < _ by linarith), ← upper_step hu ht1,he]
  rw [← he]
  exact free_lands_inside h hv hc (parameter_cluster_height hu hz)

open Polynomial in
theorem critical_finite (h : i < j) :
    {c : ℂ | (quadraticMap c)^[i] c = (quadraticMap c)^[j] c}.Finite := by
  obtain ⟨P,_,hP,he⟩ := critical_polynomial i
  obtain ⟨Q,hQ,hq,hf⟩ := critical_polynomial j
  have hm := hQ.sub_of_left (degree_lt_degree (show P.natDegree < Q.natDegree by
    rw [hP,hq]
    exact pow_lt_pow_right₀ (by norm_num) h))
  refine ((Q-P).rootSet_finite ℂ).subset ?_
  intro c hc
  change (quadraticMap c)^[i] c = (quadraticMap c)^[j] c at hc
  exact mem_rootSet.mpr ⟨hm.ne_zero,by rw [map_sub,hf,he,hc,sub_self]⟩

/-- The forward orbit of a direction under doubling. -/
def angles (u : ℂ) : Set ℂ := range (fun i => squareIter i u)

theorem first (u : ℂ) : u ∈ angles u := ⟨0,by simp [squareIter]⟩

theorem shift (u : ℂ) (i : ℕ) : squareIter i (u^2) = squareIter (i+1) u := by
  rw [add_comm,square_comp]
  simp [squareIter]

theorem angles_succ (u : ℂ) : angles u = insert u (angles (u^2)) := by
  ext v
  constructor
  · rintro ⟨_|j,rfl⟩
    · exact .inl (by simp [squareIter])
    · exact .inr ⟨j,shift u j⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact first _
    · exact ⟨j+1,(shift u j).symm⟩

theorem angular (hu : ‖u‖ = 1) : angularSystem (angles u) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    simp [squareIter,hu]
  · rintro _ ⟨i,rfl⟩
    exact ⟨i+1,square_succ i u⟩

theorem after (h : FiniteCuts (angles u)) (j : ℕ) : FiniteCuts (angles (squareIter j u)) := by
  have hi : angles (squareIter j u) ⊆ angles u := by
    rintro _ ⟨k,rfl⟩
    exact ⟨j+k,square_comp _ _ _⟩
  exact ⟨angular (h.system.1 _ (hi (first _))), h.finite.subset hi, fun _ hv => h.lands _ (hi hv)⟩

theorem critical_relation (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hl : landsAt c u x)
    (he : squareIter (i+p) u = squareIter i u) :
    (quadraticMap c)^[i] x = (quadraticMap c)^[i+p] x := by
  have hr : RayEnd c (seriesAt c) u x := ⟨chosen_chart hc,hu,hl⟩
  have hs := (ray_after hr hc (i+p)).landing
  rw [he] at hs
  exact landing_unique (ray_after hr hc i).landing hs

/-- All rational parameter rays land. At each inverse step the only possible
cluster points are earlier tips and roots of one critical orbit relation. -/
theorem cuts (hu : ‖u‖ = 1) (hp : 0 < p)
    (he : squareIter (i+p) u = squareIter i u) : FiniteCuts (angles u) := by
  induction i generalizing u with
  | zero =>
    have hper : periodicDirection p u := ⟨hu, by simpa [squareIter] using he⟩
    refine ⟨angular hu,(directions p).finite_toSet.subset ?_,?_⟩
    · rintro _ ⟨j,rfl⟩
      exact (mem_directions hp).mpr (iterated_direction hper j)
    · rintro _ ⟨j,rfl⟩
      exact (periodic_parameter_landing hp (iterated_direction hper j)).exists
  | succ i ih =>
    have hv : ‖u^2‖ = 1 := by simp [hu]
    have hf : squareIter (i+p) (u^2) = squareIter i (u^2) := by
      rw [shift,shift,show i+p+1 = i.succ+p by omega,he]
    have h := ih hv hf
    have ht : (endPoints (parameterRay u)).Finite := by
      refine ((tips_finite h).union (critical_finite (show i+1 < i+p+1 by omega))).subset ?_
      intro c hz
      by_cases hw : c ∈ rayTips (angles (u^2))
      · exact .inl hw
      have hc := parameter_cluster_height hu hz
      have hl := forward_cluster h hu (first _) hz ((free_inside h hc).mpr hw)
      exact .inr (by simpa only [mem_ofPred_eq,iterate_succ_apply] using
        critical_relation hc hv hl hf)
    obtain ⟨c,_,hl⟩ := parameter_converges hu ht
    refine ⟨angular hu,by rw [angles_succ]; exact h.finite.insert _,?_⟩
    intro v hv'
    rw [angles_succ] at hv'
    rcases hv' with rfl|hs
    · exact ⟨c,hl⟩
    · exact h.lands _ hs

theorem late_period (hu : ‖u‖ = 1) (he : squareIter (i+p) u = squareIter i u) (hj : i ≤ j) :
    periodicDirection p (squareIter j u) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [square_comp]
  exact iterated_direction ⟨by simp [squareIter,hu],(square_comp _ _ _).symm.trans he⟩ k

theorem cancel_access (hc : c ∈ mandelbrotSet) (hn : ∀ k, (quadraticMap c)^[k] x ≠ 0)
    (hu : RayEnd c (seriesAt c) u x) (hv : RayEnd c (seriesAt c) v x)
    (he : squareIter i u = squareIter i v) : u = v := by
  induction i with
  | zero => simpa [squareIter] using he
  | succ i ih =>
    rw [square_succ,square_succ] at he
    obtain h|h := sq_eq_sq_iff_eq_or_eq_neg.mp he
    · exact ih h
    have h1 := ray_after hu hc i
    have h2 := ray_after hv hc i
    exact (LeanLibrary.FixedPointAccess.no_opposite_access (chosen_chart hc) (hn i)
      _ ⟨h1.unit,h1.landing⟩ _ ⟨h2.unit,h2.landing⟩ h).elim

theorem access_period (hc : c ∈ mandelbrotSet) (hn : ∀ k, (quadraticMap c)^[k] x ≠ 0)
    (hu : RayEnd c (seriesAt c) u x) (hj : IsPeriodicPt (quadraticMap c) j x)
    (he : periodicDirection p (squareIter i u)) : periodicDirection (j*p) u := by
  have hv := ray_after hu hc (j*p)
  rw [(hj.mul_const p).eq] at hv
  refine ⟨hu.unit,cancel_access hc hn hv hu (i := i) ?_⟩
  rw [← square_comp,add_comm,square_comp]
  exact (LeanLibrary.ParameterFibers.periodic_multiple he (dvd_mul_left _ _)).2

theorem exclude_periodic (hc : IsIntegral ℤ c) (hp : 0 < p)
    (hu : periodicDirection p u) (hl : ParameterLands u c) : False := by
  obtain ⟨x,_,_,hx,hv⟩ := (landing_parabolic hp hu hl).2.1
  exact integral_not_neutral hc hp (show IsPeriodicPt (quadraticMap c) p x from hx)
    (by rw [hv,norm_one])

/-- The critical value never returns to itself at positive time. -/
def NoReturn (c : ℂ) : Prop := ∀ n : ℕ, 0 < n → (quadraticMap c)^[n] c ≠ c

theorem no_zero (hn : NoReturn c) (n : ℕ) : (quadraticMap c)^[n] c ≠ 0 := by
  intro he
  apply hn (n+1) (by omega)
  rw [iterate_succ_apply',he]
  simp [quadraticMap_def]

/-- Landing and uniqueness for every eventually periodic direction. -/
theorem rational_parameter_landing (hu : ‖u‖ = 1) (hp : 0 < p)
    (he : squareIter (i+p) u = squareIter i u) : ∃! c, ParameterLands u c := by
  obtain ⟨c,hl⟩ := (cuts hu hp he).lands u (first _)
  exact ⟨c,hl,fun _ h => tendsto_nhds_unique h hl⟩

theorem parameters_on_boundary (hv : ‖v‖ = 1) (hl : ParameterLands v d) :
    d ∈ frontier mandelbrotSet := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (parameter_cluster_height hv (lands_cluster hl)),
    isClosed_closure.mem_of_tendsto hl ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact subset_closure (parameter_ray_coord hv ht).1

theorem center_of_return (hr : (quadraticMap d)^[p] d = d) :
    d ∈ LeanLibrary.CenterPolynomial.returnCenters p := by
  have he : quadraticMap d ((quadraticMap d)^[p] 0) = d := by
    rw [← iterate_succ_apply' (quadraticMap d) p 0,iterate_succ_apply,quadraticMap_zero_right,hr]
  simpa [LeanLibrary.CenterPolynomial.returnCenters,quadraticMap_def] using he

theorem critical_boundary (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hl : landsAt c u c)
    (hp : 0 < p) (he : squareIter (i+p) u = squareIter i u) :
    c ∈ frontier mandelbrotSet ∧ NoReturn c := by
  have h := cuts hu hp he
  obtain ⟨a,ha,hc'⟩ := critical_in_cut h (first _) hc hl
  have hb := parameters_on_boundary (h.system.1 a ha) hc'
  refine ⟨hb,?_⟩
  intro n hn hr
  obtain ⟨k,_,_,⟨b,_,rfl⟩,hd⟩ := return_center_component hn (center_of_return hr)
  exact hb.2 (locus_interior k (connectedComponentIn_subset (locus k) b hd))

/-- At the last occurrence of c among the forward parameter tips, a positive
index would give a periodic access to a periodic point. Integrality
excludes parabolic parameters. Thus the original angle is a parameter
access, with no choice among the forward images left over. -/
theorem critical_parameter_exact (hc : c ∈ mandelbrotSet)
    (hu : ‖u‖ = 1) (hl : landsAt c u c)
    (hp : 0 < p) (he : squareIter (i+p) u = squareIter i u) :
    ∀ j : ℕ, ParameterLands (squareIter j u) c ↔ j = 0 := by
  classical
  have hn := (critical_boundary hc hu hl hp he).2
  have h := cuts hu hp he
  have hi : IsIntegral ℤ c := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
    (Polynomial.aeval_X c) (show i < i+p by omega) (critical_relation hc hu hl he).symm
  let P := fun j => ParameterLands (squareIter j u) c
  have bound : ∀ j, P j → j ≤ i := by
    intro j hP
    by_contra! hji
    exact exclude_periodic hi hp (late_period hu he hji.le) hP
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := critical_in_cut h (first _) hc hl
  let j := Nat.findGreatest P i
  have hj : P j := Nat.findGreatest_spec (P := P) (bound k hk) hk
  by_cases hj0 : j = 0
  · intro l
    constructor
    · intro hl
      have hle : l ≤ j := Nat.le_findGreatest (P := P) (bound _ hl) hl
      omega
    rintro rfl
    rwa [hj0] at hj
  have ht := after h (j+1)
  have hf : c ∈ freeParameters (angles (squareIter (j+1) u)) := by
    apply (free_inside ht hc).mpr
    rintro ⟨_,⟨m,rfl⟩,hm⟩
    change ParameterLands (squareIter m (squareIter (j+1) u)) c at hm
    rw [← square_comp] at hm
    have hle : j+1+m ≤ j := Nat.le_findGreatest (P := P) (bound _ hm) hm
    omega
  have hr : RayEnd c (seriesAt c) u c := ⟨chosen_chart hc,hu,hl⟩
  have hv := ray_after hr hc j
  have hf' := forward_cluster ht hv.unit (by rw [← square_succ]; exact first _) (lands_cluster hj) hf
  rw [← square_succ] at hf'
  have heq := landing_unique (ray_after hr hc (j+1)).landing hf'
  have hper : IsPeriodicPt (quadraticMap c) j ((quadraticMap c)^[j] c) := by
    obtain ⟨l,hl'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    change (quadraticMap c)^[j] ((quadraticMap c)^[j] c) = (quadraticMap c)^[j] c
    calc
      _ = (quadraticMap c)^[l] ((quadraticMap c)^[j+1] c) := by
        rw [← iterate_add_apply,← iterate_add_apply,show j+j = l+(j+1) by omega]
      _ = (quadraticMap c)^[j] c := by rw [heq, ← iterate_succ_apply,← hl']
  have hz : ∀ m, (quadraticMap c)^[m] ((quadraticMap c)^[j] c) ≠ 0 := by
    intro m
    rw [← iterate_add_apply]
    exact no_zero hn _
  have hvp : periodicDirection p (squareIter i (squareIter j u)) := by
    rw [← square_comp]
    exact late_period hu he (by omega)
  exact (exclude_periodic hi (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hp)
    (access_period hc hz hv hper hvp) hj).elim

/-- The parameter ray of a rational dynamical access to the critical value. -/
theorem critical_parameter (hc : c ∈ mandelbrotSet)
    (hu : ‖u‖ = 1) (hl : landsAt c u c)
    (hp : 0 < p) (he : squareIter (i+p) u = squareIter i u) : ParameterLands u c := by
  simpa only [squareIter,pow_zero,pow_one] using (critical_parameter_exact hc hu hl hp he 0).mpr rfl

end CriticalRay

end LeanLibrary.Tuning
