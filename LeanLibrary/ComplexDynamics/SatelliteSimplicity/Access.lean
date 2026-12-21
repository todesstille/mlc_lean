module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Circle
public import LeanLibrary.ComplexDynamics.SemicircleLift.Result

/-!
# Accesses to a point of a symmetric continuum
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteSimplicity

open Complex Function Filter Set Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.RadialAccess LeanLibrary.ExteriorApproaches LeanLibrary.NonDividingAccess

variable {D K : Set ℂ} {f : ℂ → ℂ}
variable {r : ℝ} {u z w v x : ℂ}

/-! ## The angular spread of accesses to a nonzero point

Normalize the exterior parametrization to have residue one. This permits
the same two-ray logarithm calculation as for global dynamical rays, with
no functional equation for a Böttcher coordinate.
-/

open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift

def accesses (K : Set ℂ) (f : ℂ → ℂ) (x : ℂ) : Set ℂ :=
  {u | ‖u‖ = 1 ∧ RadialLimit (outerPoint K f) u x}

def scale (K : Set ℂ) (f : ℂ → ℂ) := deriv (innerParam K f) 0

def chart (K : Set ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  scale K f / dslope (innerParam K f) 0 z

theorem scale_ne (p : OuterMap K f) : scale K f ≠ 0 :=
  (inner_conformal p).regular _ (mem_ball_self one_pos)

theorem chart_zero (p : OuterMap K f) : chart K f 0 = 1 := by
  rw [chart,dslope_same]
  exact div_self (scale_ne p)

theorem chart_analytic (p : OuterMap K f) : AnalyticOnNhd ℂ (chart K f) unitBall := by
  intro z hz
  have hn : dslope (innerParam K f) 0 z ≠ 0 := by
    by_cases h : z = 0
    · rw [h,dslope_same]; exact scale_ne p
    rw [dslope_of_ne _ h,slope_def_field,inner_zero p,sub_zero,sub_zero]
    exact div_ne_zero (param_nonzero p ⟨hz,h⟩) h
  exact analyticAt_const.div (((inner_conformal p).analytic z hz).dslope 0) hn

theorem chart_out (p : OuterMap K f) (hz : z ∈ puncturedBall) :
    chart K f z = z * (scale K f * outerPoint K f z) := by
  have hn : z ≠ 0 := hz.2
  rw [chart,dslope_of_ne _ hn,slope_def_field,inner_zero p,sub_zero,sub_zero,outerPoint]
  rw [div_div_eq_mul_div,div_eq_mul_inv]; ring

theorem toward_one :
    Tendsto (fun s : unitInterval => 1-s.val) (𝓝[≠] (1 : unitInterval)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun s : unitInterval => 1-s.val) := by fun_prop
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set unitInterval)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.mpr (lt_of_le_of_ne s.property.2 fun he => hs (Subtype.ext he))

theorem radial_band (hu : ‖u‖ = 1) (hr : r < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), radialIn u t ∈ outerBand r := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hr)),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t hp ht hi
  change 0 < t at hp
  change t < 1-r at ht
  change t < 1 at hi
  simp only [outerBand,mem_ofPred_eq,radialIn,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hi),hu,mul_one]
  constructor <;> linarith

theorem opposite_access (p : OuterMap K f) (hs : SymmetricSet K)
    (hu : u ∈ accesses K f x) : -u ∈ accesses K f (-x) := by
  refine ⟨by rw [norm_neg,hu.1],?_⟩
  have hh : RadialLimit (outerPoint K f) u x := hu.2
  refine hh.neg.congr' ?_
  filter_upwards [radial_band hu.1 (by norm_num : (1:ℝ)/2 < 1)] with t ht
  rw [← outer_odd p hs (band_punctured (by norm_num : (0:ℝ) < 1/2) ht)]
  simp [radialIn]

variable {g : ℂ → ℂ} {y : ℂ}

/-- The minimum data for the logarithmic square comparison. -/
structure End (g : ℂ → ℂ) (u x : ℂ) : Prop where
  unit : ‖u‖ = 1
  normed : g 0 = 1
  analytic : AnalyticAt ℂ g 0
  path : Continuous (closedNumerator g u x)

theorem as_end (p : OuterMap K f) (hu : u ∈ accesses K f x) :
    End (chart K f) u (scale K f * x) := by
  obtain ⟨_,he,ha⟩ := radius_ends u
  refine ⟨hu.1,chart_zero p,chart_analytic p _ (mem_ball_self one_pos), ?_⟩
  classical
  unfold closedNumerator
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 1
  · subst s
    apply continuousAt_update_same.mpr
    have hh : RadialLimit (outerPoint K f) u x := hu.2
    have hm := hh.comp toward_one
    have ht := (ha.tendsto 1).mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set unitInterval)))
    rw [he] at ht
    refine (ht.mul (tendsto_const_nhds.mul hm)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (eventually_ne_nhds (one_ne_zero : (1:unitInterval) ≠ 0))] with t ht hn
    rw [chart_out p (show radiusArg u t ∈ puncturedBall from
      ⟨radius_inside ht (radius_norm hu.1 _),radius_nonzero hu.1 hn⟩)]
    simp [radialIn,radiusArg]
  · apply (continuousAt_update_of_ne hs).mpr
    exact (chart_analytic p _ (radius_inside hs (radius_norm hu.1 s))).continuousAt.comp ha.continuousAt

/- Adapt the global two-ray argument (RayKernel through KernelEdges)
   to the weaker hypotheses of End. -/
theorem End.numerator_values (h : End g u x) :
    closedNumerator g u x 0 = 1 ∧ closedNumerator g u x 1 = u*x ∧
    ∀ s : unitInterval, s ≠ 1 → closedNumerator g u x s = g (radiusArg u s) := by
  refine ⟨?_, Function.update_self _ _ _, fun s hs => Function.update_of_ne hs _ _⟩
  rw [closedNumerator, Function.update_of_ne (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
  change g (((0 : ℝ) : ℂ) * u) = 1
  rw [Complex.ofReal_zero, zero_mul]
  exact h.normed

theorem End.kernel_at_corner (h : End g u x) (k : End g v y)
    (hl : Tendsto (fun p : ℂ × ℂ => diffKernel p.1 p.2 (g p.1) (g p.2))
      (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 1))
    (ha : ∀ᶠ s in 𝓝 (0 : unitInterval), closedNumerator g u x s = g (radiusArg u s))
    (hb : ∀ᶠ t in 𝓝 (0 : unitInterval), closedNumerator g v y t = g (radiusArg v t)) :
    ContinuousAt (rayKernel g u v x y) (0,0) := by
  have hu := radius_ends u
  have hv := radius_ends v
  have harg₀ := (hu.2.2.comp continuous_fst).prodMk (hv.2.2.comp continuous_snd)
  have harg : Tendsto (fun p : unitInterval × unitInterval => (radiusArg u p.1, radiusArg v p.2))
      (𝓝 (0, 0)) (𝓝 ((0, 0) : ℂ × ℂ)) := by
    simpa only [Function.comp_apply, hu.1, hv.1] using harg₀.tendsto ((0, 0) : unitInterval × unitInterval)
  have hvalue : rayKernel g u v x y (0, 0) = 1 := by
    change diffKernel (radiusArg u 0) (radiusArg v 0)
      (closedNumerator g u x 0) (closedNumerator g v y 0) = 1
    rw [hu.1, hv.1, (End.numerator_values h).1, (End.numerator_values k).1]
    simp [diffKernel]
  rw [ContinuousAt, hvalue]
  refine (hl.comp harg).congr' ?_
  have hfst : Tendsto (Prod.fst : unitInterval × unitInterval → unitInterval) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_fst.tendsto (0, 0)
  have hsnd : Tendsto (Prod.snd : unitInterval × unitInterval → unitInterval) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_snd.tendsto (0, 0)
  filter_upwards [hfst.eventually ha, hsnd.eventually hb] with p hp hq
  simp only [Function.comp_apply, rayKernel, hp, hq]

theorem End.kernel_off_corner (h : End g u x) (k : End g v y)
    (p : unitInterval × unitInterval) (hne : radiusArg v p.2 ≠ radiusArg u p.1) :
    ContinuousAt (rayKernel g u v x y) p := by
  have ha := (h.path.comp continuous_fst).continuousAt (x := p)
  have hb := (k.path.comp continuous_snd).continuousAt (x := p)
  have hz := ((radius_ends u).2.2.comp continuous_fst).continuousAt (x := p)
  have hw := ((radius_ends v).2.2.comp continuous_snd).continuousAt (x := p)
  unfold rayKernel diffKernel
  exact ha.sub (hz.mul ((hb.sub ha).div (hw.sub hz) (sub_ne_zero.mpr hne)))

theorem End.kernel_origin (h : End g u x) :
    Tendsto (fun p : ℂ × ℂ => diffKernel p.1 p.2 (g p.1) (g p.2))
      (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 1) := by
  have ha := h.analytic
  obtain ⟨C,hc,V,hv,hb⟩ := local_lipschitz ha
  apply kernel_limit ha h.normed hc
  have hp : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), p.1 ∈ V ∧ p.2 ∈ V :=
    by
      have hf : Tendsto Prod.fst (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 (0 : ℂ)) := continuous_fst.tendsto _
      have hs : Tendsto Prod.snd (𝓝 ((0,0) : ℂ × ℂ)) (𝓝 (0 : ℂ)) := continuous_snd.tendsto _
      have ha' : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), p.1 ∈ V := hf hv
      have hb' : ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), p.2 ∈ V := hs hv
      exact ha'.and hb'
  exact hp.mono (fun _ hw => kernel_estimate hc (hb _ hw.1 _ hw.2))

theorem End.kernel_continuous (h : End g u x) (k : End g v y) (hne : u ≠ v) :
    Continuous (rayKernel g u v x y) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,t⟩
  by_cases he : radiusArg v t = radiusArg u s
  · obtain ⟨rfl,rfl⟩ := radius_distinct h.unit k.unit hne he
    exact End.kernel_at_corner h k (End.kernel_origin h)
      (numerator_near_zero _ _ _) (numerator_near_zero _ _ _)
  · exact End.kernel_off_corner h k _ he

theorem End.ray_axes (h : End g u x) (k : End g v y) :
    (∀ t, rayKernel g u v x y (0,t) = 1) ∧ (∀ s, rayKernel g u v x y (s,0) = 1) := by
  have hleft (t : unitInterval) : rayKernel g u v x y (0, t) = 1 := by
    change diffKernel (radiusArg u 0) (radiusArg v t)
      (closedNumerator g u x 0) (closedNumerator g v y t) = 1
    rw [(radius_ends u).1, (End.numerator_values h).1]
    exact (kernel_axes 0 _ 1 _).1
  refine ⟨hleft, ?_⟩
  intro s
  by_cases hs : s = 0
  · subst s
    exact hleft 0
  · have hz : radiusArg u s ≠ 0 := by
      intro he
      apply hs
      apply Subtype.ext
      change s.val = (0 : ℝ)
      simpa only [he, norm_zero] using (radius_norm h.unit s).symm
    change diffKernel (radiusArg u s) (radiusArg v 0)
      (closedNumerator g u x s) (closedNumerator g v y 0) = 1
    rw [(radius_ends v).1, (End.numerator_values k).1]
    exact (kernel_axes _ 0 _ 1).2 hz

theorem End.value_end (h : End g u x) : closedValue g u x 1 = x := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
  rw [closedValue, (End.numerator_values h).2.1, (radius_ends u).2.1]
  exact mul_div_cancel_left₀ x hu

theorem End.kernel_top (h : End g u x) (k : End g v y)
    (hn : u ≠ v) (s : unitInterval) :
    rayKernel g u v x y (s,1) * edgeFactor u v s = rayDifference g u x y s := by
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [k.unit]; exact one_ne_zero)
  have he : v ≠ radiusArg u s := by
    intro he
    have hr : radiusArg v (1 : unitInterval) = radiusArg u s :=
      (radius_ends v).2.1.trans he
    exact one_ne_zero (radius_distinct h.unit k.unit hn hr).2
  change diffKernel (radiusArg u s) (radiusArg v 1)
    (closedNumerator g u x s) (closedNumerator g v y 1) * edgeFactor u v s =
      rayDifference g u x y s
  rw [(radius_ends v).2.1, (End.numerator_values k).2.1, kernel_formula he]
  unfold edgeFactor rayDifference
  field_simp [hv, sub_ne_zero.mpr he]

theorem End.kernel_right (h : End g u x) (k : End g v y)
    (hn : u ≠ v) (t : unitInterval) :
    rayKernel g u v x y (1,t) * edgeFactor v u t = rayDifference g v y x t := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
  have he : radiusArg v t ≠ u := by
    intro he
    have hr : radiusArg v t = radiusArg u 1 := he.trans (radius_ends u).2.1.symm
    exact one_ne_zero (radius_distinct h.unit k.unit hn hr).1
  change diffKernel (radiusArg u 1) (radiusArg v t)
    (closedNumerator g u x 1) (closedNumerator g v y t) * edgeFactor v u t =
      rayDifference g v y x t
  rw [(radius_ends u).2.1, (End.numerator_values h).2.1, kernel_formula he]
  unfold edgeFactor rayDifference
  field_simp [hu, sub_ne_zero.mpr he]
  ring

theorem access_distinct (hu : u ∈ accesses K f x) (hv : v ∈ accesses K f y)
    (hxy : x ≠ y) : u ≠ v := by
  rintro rfl
  exact hxy (tendsto_nhds_unique hu.2 hv.2)

theorem access_inner (p : OuterMap K f) (hu : u ∈ accesses K f x)
    {s : unitInterval} (hs : s ≠ 0) (ht : s ≠ 1) :
    radiusArg u s ∈ puncturedBall ∧
    closedValue (chart K f) u (scale K f*x) s = scale K f * outerPoint K f (radiusArg u s) := by
  have hz : radiusArg u s ∈ puncturedBall :=
    ⟨radius_inside ht (radius_norm hu.1 _),radius_nonzero hu.1 hs⟩
  refine ⟨hz,?_⟩
  rw [closedValue,(End.numerator_values (as_end p hu)).2.2 _ ht,chart_out p hz]
  exact mul_div_cancel_left₀ _ (radius_nonzero hu.1 hs)

theorem access_square (p : OuterMap K f) (hu : u ∈ accesses K f x)
    (hv : v ∈ accesses K f y) (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ y) :
    ∃ L, SquareLog (rayKernel (chart K f) u v (scale K f*x) (scale K f*y)) L := by
  have hh := as_end p hu
  have hk := as_end p hv
  obtain ⟨ha,hb⟩ := End.ray_axes hh hk
  have hne := access_distinct hu hv hn
  suffices ∀ q, rayKernel (chart K f) u v (scale K f*x) (scale K f*y) q ≠ 0 by
    obtain ⟨L,hL,he,hs⟩ := square_lift (End.kernel_continuous hh hk hne) this ha
    exact ⟨L,hL,he,hs,lift_base hL he hs hb⟩
  rintro ⟨s,t⟩
  by_cases hs : s = 0
  · rw [hs,ha]; exact one_ne_zero
  by_cases ht : t = 0
  · rw [ht,hb]; exact one_ne_zero
  have hi : radiusArg v t ≠ radiusArg u s := fun he => hs (radius_distinct hu.1 hv.1 hne he).1
  apply kernel_nonzero_of_values (radius_nonzero hu.1 hs) (radius_nonzero hv.1 ht) hi
  change closedValue _ _ _ _ ≠ closedValue _ _ _ _
  intro he
  by_cases hs' : s = 1
  · subst s
    rw [End.value_end hh] at he
    by_cases ht' : t = 1
    · subst t
      rw [End.value_end hk] at he
      exact hn (mul_left_cancel₀ (scale_ne p) he)
    obtain ⟨hi',he'⟩ := access_inner p hv ht ht'
    exact (point_spec p hi').1 ((mul_left_cancel₀ (scale_ne p) (he.trans he')) ▸ hx)
  obtain ⟨hi',he'⟩ := access_inner p hu hs hs'
  rw [he'] at he
  by_cases ht' : t = 1
  · subst t
    rw [End.value_end hk] at he
    exact (point_spec p hi').1 ((mul_left_cancel₀ (scale_ne p) he).symm ▸ hy)
  obtain ⟨hj,ej⟩ := access_inner p hv ht ht'
  exact hi ((outer_coordinates p).1.injOn hj hi'
    (mul_left_cancel₀ (scale_ne p) (ej.symm.trans he.symm)))

theorem normalized_opposite (p : OuterMap K f) (hs : SymmetricSet K)
    (hu : u ∈ accesses K f x) (s : unitInterval) :
    closedNumerator (chart K f) (-u) (-(scale K f*x)) s =
    closedNumerator (chart K f) u (scale K f*x) s := by
  by_cases h : s = 1
  · simp [h,closedNumerator]
  have he : radiusArg (-u) s = -radiusArg u s := by simp [radiusArg]
  simp only [closedNumerator, Function.update_of_ne h,he]
  by_cases h0 : s = 0
  · simp [h0,(radius_ends u).1]
  have hz : radiusArg u s ∈ puncturedBall :=
    ⟨radius_inside h (radius_norm hu.1 _),radius_nonzero hu.1 h0⟩
  have hn : -radiusArg u s ∈ puncturedBall := by simpa [puncturedBall,unitBall,mem_ball] using hz
  rw [chart_out p hn,chart_out p hz,outer_odd p hs hz]
  ring

theorem access_turn (p : OuterMap K f) (hs : SymmetricSet K) (hx : x ∈ K) (hn : x ≠ 0)
    (hu : u ∈ accesses K f x) (hv : v ∈ accesses K f x) :
    let g := chart K f
    let y := scale K f*x
    Complex.exp (logTip g y u) = (2*y)*u ∧
      |angularLift g y u - angularLift g y v| < Real.pi := by
  have h := as_end p hu
  have hv' := opposite_access p hs hv
  have k := as_end p hv'
  have ht := access_distinct hu hv' (opposite_tip hn)
  obtain ⟨L,hL⟩ := access_square p hu hv' hx ((hs x).mpr hx) (opposite_tip hn)
  rw [mul_neg] at k hL
  have ha := path_log_change (path_log_product (log_top hL) (normalized_edge h.unit k.unit ht))
    (End.kernel_top h k ht)
  have hb := path_log_change (path_log_product (log_right hL) (normalized_edge k.unit h.unit ht.symm))
    (End.kernel_right h k ht)
  constructor
  · dsimp only [logTip,rayLog]
    rw [path_branch_eq ha,ha.identity 1,rayDifference,(End.numerator_values h).2.1,(radius_ends u).2.1]; ring
  · apply lift_bound h.unit k.unit ht
    · exact common_corner (path_branch_eq ha) (path_branch_eq hb)
    · exact antipodal_turn (antipodal_difference (normalized_opposite p hs hv))

theorem short_accesses (p : OuterMap K f) (hs : SymmetricSet K)
    (hx : x ∈ K) (hn : x ≠ 0) (hw : w ∈ accesses K f x) :
    Short (accesses K f x) w := by
  let L := logTip (chart K f) (scale K f*x)
  let A := fun u => (L u).im - (L w).im
  refine ⟨A '' accesses K f x, ⟨w,hw,sub_self _⟩, ?_, ?_⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    change |((L u).im - (L w).im) - ((L v).im - (L w).im)| < _
    rw [sub_sub_sub_cancel_right]
    exact (access_turn p hs hx hn hu hv).2
  rw [image_image]
  apply EqOn.image_eq_self
  intro u hu
  have he : Complex.exp (L u - L w) = u / w := by
    have hc : 2 * (scale K f * x) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero (scale_ne p) hn)
    rw [Complex.exp_sub,(access_turn p hs hx hn hu hw).1,
      (access_turn p hs hx hn hw hw).1,mul_div_mul_left _ _ hc]
  have hr : (L u - L w).re = 0 := Real.exp_injective (by
    rw [← Complex.norm_exp,he,norm_div,hu.1,hw.1,Real.exp_zero,div_one])
  have hi : ((A u):ℂ)*I = L u - L w := by
    simpa [hr,A] using Complex.re_add_im (L u-L w)
  change arc w (A u) = u
  rw [arc,hi,he,mul_div_cancel₀ _ (nz hw.1)]

end LeanLibrary.SatelliteSimplicity
