module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Result
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Result

/-!
# Moving a quadratic-like restriction by a local conjugacy
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.ClosedPullback LeanLibrary.CriticalRenormalization LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorLogarithm LeanLibrary.MilnorGeometry LeanLibrary.SatelliteSimplicity
open LeanLibrary.SimplePhases LeanLibrary.TrappedReturn

variable {c x v : ℂ} {m n q : ℕ} {U A D V K : Set ℂ}

open LeanLibrary.ConformalPullback LeanLibrary.QuadraticDegree LeanLibrary.FullPlaneDomains
open LeanLibrary.FullPreimages LeanLibrary.BufferedReturn LeanLibrary.ReturnFilledSet
open LeanLibrary.PolynomialLikeReturn LeanLibrary.CriticalPhase LeanLibrary.ConformalTarget
open LeanLibrary.MarkedStraightening

def collars (F : ℂ → ℂ) (D : Set ℂ) : ℕ → Set ℂ
  | 0 => D
  | l+1 => pullDomain F (collars F D l) (collars F D l)

theorem one_collar (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U) :
    Thickening c m U (pullDomain ((quadraticMap c)^[m+1]) D D) D := by
  let F := (quadraticMap c)^[m+1]
  have ha := t.buffer.source
  have hs : c ∈ staysIn F D := by rw [← t.exactSet] at hc; exact hc
  have hf : ConformalOn ((quadraticMap c)^[m]) (pullDomain F D D) (quadraticMap c ⁻¹' D) := by
    unfold F
    rw [pull_factor]
    exact pull_conformal t.factor (preimage_mono (subset_closure.trans t.buffer.strict))
      (ha.opened.preimage (differentiable_quadraticMap c).continuous)
  have hd := iterate_degree hf ha.opened ha.connected (hs 0)
  have hk := t.buffer.degree.proper _ t.buffer.strict ha.bounded.isCompact_closure
  refine ⟨⟨hd,return_domain_full hd ha,ha,?_⟩,hf,?_⟩
  · exact (closure_minimal (inter_subset_inter_right D (preimage_mono subset_closure))
      hk.isClosed).trans inter_subset_left
  · rw [← t.exactSet]
    refine Subset.antisymm (fun _ hz j => (hz j).1) (fun _ hz j => ⟨hz j,?_⟩)
    exact stays_shift hz j 1

theorem collars_thick (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U) (l : ℕ) :
    let T := collars ((quadraticMap c)^[m+1]) D
    ∃ B, Thickening c m U (T l) B ∧ Thickening c m U (T (l+1)) (T l) := by
  induction l with
  | zero => exact ⟨_,t,one_collar t hc⟩
  | succ l ih =>
    obtain ⟨_,_,u⟩ := ih
    exact ⟨_,u,one_collar u hc⟩

theorem restrict_thickening (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U)
    (ho : IsOpen A) (hi : quadraticMap c ⁻¹' trapped c (m+1) U ⊆ A) :
    ∃ W B, Thickening c m U W B ∧ quadraticMap c ⁻¹' B ⊆ A := by
  let F := (quadraticMap c)^[m+1]
  let T := collars F D
  let L : ℕ → Set ℂ := fun l => closure (quadraticMap c ⁻¹' T l)
  have ht (l : ℕ) : Thickening c m U (T (l+1)) (T l) := by
    obtain ⟨_,_,h⟩ := collars_thick t hc l
    exact h
  have hs (l : ℕ) : L (l+1) ⊆ quadraticMap c ⁻¹' T l :=
    strict_preimage (differentiable_quadraticMap c).continuous (ht l).buffer.strict
  have ha : Antitone L := antitone_nat_of_succ_le (fun l => (hs l).trans subset_closure)
  have hk (l : ℕ) : IsCompact (L l) := by
    have hh := (ht l).buffer.target
    exact (full_quadratic_pull hh (ht l).buffer.degree.value).bounded.isCompact_closure
  have hm : (⋂ l, L l) ⊆ A := by
    intro z hz
    have hall : ∀ l, quadraticMap c z ∈ T l := fun l => hs l (mem_iInter.mp hz (l+1))
    have step : ∀ j l : ℕ, F^[j] (quadraticMap c z) ∈ T l := by
      intro j
      induction j with
      | zero => exact hall
      | succ j ih =>
        intro l
        rw [iterate_succ_apply']
        exact (ih (l+1)).2
    apply hi
    rw [← t.exactSet]
    exact fun j => step j 0
  obtain ⟨l,hl⟩ := nested_neighborhood ha hk ho hm
  exact ⟨_,_,ht l,subset_closure.trans hl⟩

/-! ## Conjugacy of quadratic-like restrictions -/

variable {F G : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ} {d : ℂ}

theorem image_domain (φ : ℂ ≃ₜ ℂ) (h : FullDomain D) : FullDomain (φ '' D) := by
  refine ⟨φ.isOpenMap _ h.opened,h.connected.image _ φ.continuous.continuousOn,
    image_bounded φ.continuous h.bounded.isCompact_closure,?_⟩
  rw [φ.image_eq_preimage_symm]
  exact full_preimage φ.symm.isHomeomorph.isProperMap φ.symm.isOpenMap h

theorem regular_pull (hf : AnalyticAt ℂ F x) (hg : AnalyticAt ℂ G (φ x))
    (hh : ∀ᶠ z in 𝓝 x, φ (F z) = G (φ z)) (hn : deriv G (φ x) ≠ 0) : deriv F x ≠ 0 := by
  obtain ⟨B,hb,hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hg).mpr hn
  refine (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hf).mp
    ⟨{z | φ (F z) = G (φ z)} ∩ φ ⁻¹' B,inter_mem hh (φ.continuous.continuousAt hb),?_⟩
  intro z hz w hw he
  exact φ.injective (hi hz.2 hw.2 (hz.1.symm.trans ((congrArg φ he).trans hw.1)))

theorem critical_transfer (hf : AnalyticAt ℂ F x) (hg : AnalyticAt ℂ G (φ x))
    (hh : ∀ᶠ z in 𝓝 x, φ (F z) = G (φ z)) :
    deriv G (φ x) = 0 ↔ deriv F x = 0 := by
  rw [← not_iff_not]
  refine ⟨regular_pull hf hg hh,?_⟩
  have he : ∀ᶠ z in 𝓝 (φ x), φ.symm (G z) = F (φ.symm z) := by
    have hu : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa only [ContinuousAt,φ.symm_apply_apply] using (φ.symm.continuous.continuousAt (x := φ x))
    filter_upwards [hu.eventually hh] with z hz
    rw [φ.apply_symm_apply] at hz
    rw [← hz,φ.symm_apply_apply]
  simpa only [φ.symm_apply_apply] using regular_pull hg
    (show AnalyticAt ℂ F (φ.symm (φ x)) by simpa using hf) he

theorem degree_transfer (h : DegreeTwoOn F D V v) (hg : Differentiable ℂ G)
    (hh : ∀ z ∈ D, φ (F z) = G (φ z)) : DegreeTwoOn G (φ '' D) (φ '' V) (φ v) := by
  refine ⟨φ.isOpenMap _ h.source,h.connected.image _ φ.continuous.continuousOn,
    φ.isOpenMap _ h.target,mem_image_of_mem _ h.value,fun z _ => hg.analyticAt z,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [← hh z hz]
    exact mem_image_of_mem _ (h.maps hz)
  · intro B hi hb
    have hr : φ.symm '' B ⊆ V := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨w,hw,rfl⟩ := hi hz
      simpa
    have he : pullDomain G (φ '' D) B = φ '' pullDomain F D (φ.symm '' B) := by
      rw [φ.symm.image_eq_preimage_symm,Homeomorph.symm_symm]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z,hz,rfl⟩,hu⟩
        exact ⟨z,⟨hz,show φ (F z) ∈ B by rw [hh z hz]; exact hu⟩,rfl⟩
      · rintro _ ⟨z,⟨hz,hu⟩,rfl⟩
        exact ⟨mem_image_of_mem _ hz,show G (φ z) ∈ B by rw [← hh z hz]; exact hu⟩
    rw [he]
    exact (h.proper _ hr (hb.image φ.symm.continuous)).image φ.continuous
  · rintro _ ⟨z,hz,rfl⟩
    rw [critical_transfer (h.analytic z hz) (hg.analyticAt _)
      (eventually_of_mem (h.source.mem_nhds hz) hh),h.critical z hz,← hh z hz,φ.injective.eq_iff]
  · obtain ⟨z,⟨hz,he⟩,hu⟩ := h.special
    refine ⟨φ z,⟨mem_image_of_mem _ hz,by rw [← hh z hz,he]⟩,?_⟩
    rintro _ ⟨⟨w,hw,rfl⟩,he'⟩
    exact congrArg φ (hu w ⟨hw,φ.injective ((hh w hw).trans he')⟩)
  · rintro _ ⟨w,hw,rfl⟩ hn
    obtain ⟨u,z,hne,he⟩ := h.regular w hw (fun e => hn (congrArg φ e))
    refine ⟨φ u,φ z,φ.injective.ne hne,?_⟩
    intro b
    obtain ⟨a,rfl⟩ := φ.surjective b
    rw [φ.injective.eq_iff,φ.injective.eq_iff,← he,φ.injective.mem_set_image]
    exact and_congr_right (fun ha => by rw [← hh a ha,φ.injective.eq_iff])

theorem stays_transfer (hh : ∀ z ∈ D, φ (F z) = G (φ z)) :
    staysIn G (φ '' D) = φ '' staysIn F D := by
  ext b
  obtain ⟨z,rfl⟩ := φ.surjective b
  rw [φ.injective.mem_set_image]
  constructor
  · intro hz
    have step : ∀ j, φ (F^[j] z) = G^[j] (φ z) ∧ F^[j] z ∈ D := by
      intro j
      have he : φ (F^[j] z) = G^[j] (φ z) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have hm := hz j
          rw [← ih,φ.injective.mem_set_image] at hm
          rw [iterate_succ_apply',hh _ hm,ih,iterate_succ_apply']
      exact ⟨he,φ.injective.mem_set_image.mp (he.symm ▸ hz j)⟩
    exact fun j => (step j).2
  · intro hz j
    have he : φ (F^[j] z) = G^[j] (φ z) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',hh _ (hz j),ih,iterate_succ_apply']
    exact ⟨_,hz j,he⟩

/-- The ambient conjugacy on a neighborhood suffices. The small
restriction on the source plane is chosen inside that neighborhood. -/
theorem move_restriction (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U)
    (hg : Differentiable ℂ G) (ho : IsOpen A) (hi : quadraticMap c ⁻¹' trapped c (m+1) U ⊆ A)
    (hh : ∀ z ∈ A, φ ((quadraticMap c)^[m+1] z) = G (φ z)) :
    ∃ B W, QuadraticLike G B W ∧ staysIn G B = φ '' (quadraticMap c ⁻¹' trapped c (m+1) U) := by
  obtain ⟨B,W,k,hi'⟩ := restrict_thickening t hc ho hi
  have hs : c ∈ staysIn ((quadraticMap c)^[m+1]) B := by rwa [k.exactSet]
  have hb : c ∈ B := hs 0
  have ht := strict_preimage (differentiable_quadraticMap c).continuous k.buffer.strict
  have hj : ∀ z ∈ quadraticMap c ⁻¹' B, φ ((quadraticMap c)^[m+1] z) = G (φ z) :=
    fun z hz => hh z (hi' (ht (subset_closure hz)))
  have he := degree_transfer (rotated_degree (quadratic_first_degree k.buffer.source hb) k.factor) hg hj
  refine ⟨_,_,degree_quadratic_like he (image_domain _ (full_quadratic_pull k.buffer.source hb))
    (image_domain _ (full_quadratic_pull k.buffer.target k.buffer.degree.value)) ?_,?_⟩
  · rw [← φ.image_closure]
    exact image_mono ht
  · rw [stays_transfer hj,stays_preimage,k.exactSet]

/-- A straightening of the critical-point phase necessarily fixes zero. -/
theorem straightening_zero (h : Straightens ((quadraticMap c)^[m+1]) K d φ)
    (hz : (0 : ℂ) ∈ K) : φ 0 = 0 := by
  obtain ⟨B,ho,hi,hh⟩ := h.conjugates
  have he : deriv ((quadraticMap c)^[m+1]) 0 = 0 := by
    rw [iterate_succ,deriv_comp _ ((differentiable_quadraticMap c).iterate m _)
      (differentiable_quadraticMap c _),deriv_quadraticMap,mul_zero,mul_zero]
  have hn := (critical_transfer (((differentiable_quadraticMap c).iterate (m+1)).analyticAt 0)
    ((differentiable_quadraticMap d).analyticAt (φ 0))
    (eventually_of_mem (ho.mem_nhds (hi hz)) hh)).mpr he
  rwa [deriv_quadraticMap,mul_eq_zero,or_iff_right (by norm_num : (2 : ℂ) ≠ 0)] at hn

theorem conjugate_power (h : Straightens F K d φ) (hf : Continuous F)
    (hi : MapsTo F K K) (l : ℕ) :
    ∃ B, IsOpen B ∧ K ⊆ B ∧ ∀ z ∈ B, φ (F^[l] z) = (quadraticMap d)^[l] (φ z) := by
  induction l with
  | zero => exact ⟨univ,isOpen_univ,subset_univ _,fun _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨A,ha,hs,hh⟩ := h.conjugates
    obtain ⟨B,hb,ht,hk⟩ := ih
    refine ⟨A ∩ F ⁻¹' B,ha.inter (hb.preimage hf),fun _ hz => ⟨hs hz,ht (hi hz)⟩,?_⟩
    intro z hz
    rw [iterate_succ_apply,hk _ hz.2,hh _ hz.1,iterate_succ_apply]

/-- Two straightenings of nested restrictions induce a straightening
between the normalized dynamical planes. -/
theorem relative_straightening {L : Set ℂ} {e : ℂ} {ψ : ℂ ≃ₜ ℂ}
    (h : Straightens F K d φ) (hf : Continuous F) (hi : MapsTo F K K)
    (hl : L ⊆ K) (hj : Straightens (F^[n]) L e ψ) :
    Straightens ((quadraticMap d)^[n]) (φ '' L) e (φ.symm.trans ψ) := by
  obtain ⟨A,ha,hs,hh⟩ := conjugate_power h hf hi n
  obtain ⟨B,hb,ht,hk⟩ := hj.conjugates
  constructor
  · have he : (fun x => (φ.symm.trans ψ) (φ x)) = ψ := by ext; simp
    rw [image_image,he,hj.filled_image]
  · refine ⟨φ '' (A ∩ B),φ.isOpenMap _ (ha.inter hb),
      image_mono (subset_inter (hl.trans hs) ht),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [← hh z hz.1]
    simpa using hk z hz.2

theorem image_phase (h : Straightens ((quadraticMap c)^[n]) K d φ)
    (hi : MapsTo ((quadraticMap c)^[n]) K K) (hl : A ⊆ K) (l : ℕ) :
    phase d (φ '' A) l = φ '' phase c A (n*l) := by
  obtain ⟨_,_,ht,hh⟩ := conjugate_power h ((differentiable_quadraticMap c).iterate n).continuous hi l
  unfold phase
  rw [iterate_mul,image_image,image_image]
  exact image_congr (fun _ hz => (hh _ (ht (hl hz))).symm)

theorem relative_phases (h : Straightens ((quadraticMap c)^[n]) K d φ)
    (hi : MapsTo ((quadraticMap c)^[n]) K K) (hl : A ⊆ K)
    (hn : 0 < n) (hs : SimplePhases c A (n*q)) :
    SimplePhases d (φ '' A) q := by
  intro a b ha hb he
  rw [image_phase h hi hl,image_phase h hi hl,← image_sdiff φ.injective]
  exact (hs _ _ (Nat.mul_lt_mul_of_pos_left ha hn) (Nat.mul_lt_mul_of_pos_left hb hn)
    (fun e => he (Nat.eq_of_mul_eq_mul_left hn e))).image _ φ.continuous.continuousOn

theorem relative_contacts (h : Straightens ((quadraticMap c)^[n]) K d φ)
    (hi : MapsTo ((quadraticMap c)^[n]) K K) (hl : A ⊆ K) (hn : 0 < n)
    {r : ℕ} (hx : x ∈ A)
    (hs : ∀ a b : ℕ, a < n*q → b < n*q → a ≠ b →
      phase c A a ∩ phase c A b =
        if a % (n*r) = b % (n*r) then {(quadraticMap c)^[a] x} else ∅) :
    ∀ a b : ℕ, a < q → b < q → a ≠ b →
      phase d (φ '' A) a ∩ phase d (φ '' A) b =
        if a % r = b % r then {(quadraticMap d)^[a] (φ x)} else ∅ := by
  intro a b ha hb he
  obtain ⟨_,_,ht,hh⟩ := conjugate_power h ((differentiable_quadraticMap c).iterate n).continuous hi a
  rw [image_phase h hi hl,image_phase h hi hl,← image_inter φ.injective,
    hs _ _ (Nat.mul_lt_mul_of_pos_left ha hn) (Nat.mul_lt_mul_of_pos_left hb hn)
      (fun e => he (Nat.eq_of_mul_eq_mul_left hn e)),
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,iterate_mul,← hh _ (ht (hl hx))]
  by_cases e : a % r = b % r
  · rw [ite_eq_left e,ite_eq_left (congrArg (n * ·) e),image_singleton]
  · rw [ite_eq_right e,ite_eq_right (fun h => e (Nat.eq_of_mul_eq_mul_left hn h)),image_empty]

end LeanLibrary.SatelliteNesting
