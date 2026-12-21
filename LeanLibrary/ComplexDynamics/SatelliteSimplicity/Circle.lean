module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.Collar

/-!
# Expansion and order on the circle
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteSimplicity

open Complex Function Filter Set Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates

variable {F H : ℂ → ℂ} {r : ℝ} {u z : ℂ}
variable {D K : Set ℂ} {f : ℂ → ℂ}

/-! ## Nondegenerate angular dynamics -/

def rate (B : ℂ → ℂ) (u : ℂ) := deriv B u * u / B u

theorem nz (hu : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)

theorem radial_in (hu : ‖u‖ = 1) :
    Tendsto (fun t : ℝ => (t:ℂ)*u) (𝓝[<] (1:ℝ)) (𝓝[unitBall] u) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Continuous (fun t : ℝ => (t:ℂ)*u) := by fun_prop
    have he := (ht.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simp only [ofReal_one,one_mul] at he
    exact he
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with t ht ht'
    simpa [unitBall,mem_ball,norm_mul,hu,Real.norm_of_nonneg (le_of_lt (show 0 < t from ht'))]
      using (show t < 1 from ht)

theorem radial_rate {B : ℂ → ℂ} {n : ℕ} (hu : ‖u‖ = 1) (hv : ‖B u‖ = 1)
    (hd : DifferentiableAt ℂ B u)
    (he : ∀ᶠ z in 𝓝[unitBall] u, ‖B z‖ ≤ ‖z‖^n) : n ≤ (rate B u).re := by
  let R := fun t : ℂ => B (t*u) / B u
  have hr : HasDerivAt R (rate B u) ((1:ℝ):ℂ) := by
    have hh : HasDerivAt B (deriv B u) (((1:ℝ):ℂ)*u) := by simpa using hd.hasDerivAt
    simpa [R,rate,Function.comp_def] using
      (hh.comp (((1:ℝ):ℂ)) ((hasDerivAt_id' (((1:ℝ):ℂ))).mul_const u)).div_const (B u)
  have heq : (R 1).re = 1 := by simp [R,div_self (nz hv)]
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hr.real_of_complex).1
  have hp := (hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_pow n (1:ℝ))).1
  simp only [one_pow,mul_one] at hp
  apply le_of_tendsto_of_tendsto hp hs
  filter_upwards [(radial_in hu).eventually he,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with t ht hl hpos
  have hi : (R t).re ≤ t^n := by
    apply le_trans (Complex.re_le_norm _)
    simpa [R,norm_div,norm_mul,hv,hu,Real.norm_of_nonneg (le_of_lt (show 0 < t from hpos))] using ht
  simp only [slope_def_field, ofReal_one,heq,one_pow]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (le_of_lt (show t < 1 from hl)))
    (sub_le_sub_right hi 1)

structure Expands (H : ℂ → ℂ) (n : ℕ) : Prop where
  bound : ∀ u : ℂ, ‖u‖ = 1 → 2 ≤ (rate (H^[n]) u).re

theorem expands (h : Restriction F D K) (p : OuterMap K f)
    (b : Collar K f F H r) : ∃ n, Expands H n := by
  obtain ⟨n,hn⟩ := collar_power h p b
  exact ⟨n,⟨fun u hu => by simpa using (radial_rate hu (b.regular hu n).2
          (b.regular hu n).1.differentiableAt (hn u hu))⟩⟩

/-- Parametrize the circle, starting at an arbitrary marked direction. -/
def arc (w : ℂ) (t : ℝ) := w * Complex.exp (t * I)

theorem arc_unit {w : ℂ} (hw : ‖w‖ = 1) (t : ℝ) : ‖arc w t‖ = 1 := by
  simp [arc,hw]

theorem arc_zero (w : ℂ) : arc w 0 = w := by simp [arc]

theorem arc_cont (w : ℂ) : Continuous (arc w) := by unfold arc; fun_prop

theorem lift_rate {w : ℂ} {B : ℂ → ℂ} {G : ℝ → ℝ} (hw : ‖w‖ = 1)
    (hg : Continuous G) (he : ∀ t, arc w (G t) = B (arc w t)) (t : ℝ)
    (ha : DifferentiableAt ℂ B (arc w t)) :
    HasDerivAt G (rate B (arc w t)).re t := by
  let L : ℂ → ℂ := fun z => w * Complex.exp (z * I)
  let Y : ℂ → ℂ := fun z => B (L z) / B (L t)
  have hn : B (L t) ≠ 0 := nz (by change ‖B (arc w t)‖ = 1; rw [← he]; exact arc_unit hw _)
  have hy : Y t = 1 := div_self hn
  have hd : HasDerivAt L (L t * I) (t:ℂ) := by
    simpa [L,mul_assoc] using (((hasDerivAt_id' (t:ℂ)).mul_const I).cexp.const_mul w)
  have hY : HasDerivAt Y (deriv B (L t) * (L t * I) / B (L t)) (t:ℂ) :=
    (ha.hasDerivAt.comp (t:ℂ) hd).div_const _
  have hZ : HasDerivAt (fun z => Complex.log (Y z) / I) (rate B (arc w t)) (t:ℂ) := by
    have hh := (hY.clog (by rw [hy];exact one_mem_slitPlane)).div_const I
    convert hh using 1
    unfold rate
    change deriv B (L t) * L t / B (L t) = _
    rw [hy,div_one]
    field_simp
  have hj : ∀ᶠ s in 𝓝 t, G s - G t ∈ Ioc (-Real.pi) Real.pi :=
    (hg.continuousAt.sub continuousAt_const).eventually
      (Ioc_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
  apply (hZ.real_of_complex.add_const (G t)).congr_of_eventuallyEq
  filter_upwards [hj] with s hs
  have e : Y s = Complex.exp (((G s-G t : ℝ):ℂ)*I) := by
    change B (arc w s) / B (arc w t) = _
    rw [← he,← he,arc,arc,mul_div_mul_left _ _ (nz hw),Complex.ofReal_sub,sub_mul, Complex.exp_sub]
  rw [e,Complex.log_exp (by simpa using hs.1) (by simpa using hs.2),mul_div_cancel_right₀ _ I_ne_zero,
    ofReal_re,sub_add_cancel]

theorem circle_lift (b : Collar K f F H r) {w : ℂ} (hw : ‖w‖ = 1) (hf : H w = w) :
    ∃ G : ℝ → ℝ, Continuous G ∧ G 0 = 0 ∧ ∀ t, arc w (G t) = H (arc w t) := by
  let Y := fun t => H (arc w t) / w
  have hc : Continuous Y := continuous_iff_continuousAt.mpr fun t =>
    (((b.hol _ (arc_unit hw t)).continuousAt.comp
      (arc_cont w).continuousAt).div_const _)
  have hu : ∀ t, ‖Y t‖ = 1 := fun t => by
    simp [Y,b.circle _ (arc_unit hw t),hw]
  let E : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  let Q : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨Y t,nz (hu t)⟩,hc.subtype_mk _⟩
  have h0 : E 0 = Q 0 := Subtype.ext (show Complex.exp 0 = Y 0 by
    simp [Y,arc_zero,hf,div_self (nz hw)])
  have hcov : IsCoveringMap E := Complex.isCoveringMap_exp
  obtain ⟨L,⟨hl,he⟩,_⟩ := hcov.existsUnique_continuousMap_lifts Q 0 0 h0
  refine ⟨fun t => (L t).im, Complex.continuous_im.comp L.continuous,
    by simp [hl],fun t => ?_⟩
  have ht : Complex.exp (L t) = Y t := congrArg Subtype.val (congrFun he t)
  have hr : (L t).re = 0 := Real.exp_injective (by rw [← Complex.norm_exp,ht,hu,Real.exp_zero])
  have hi : ((L t).im : ℂ) * I = L t := by simpa [hr] using Complex.re_add_im (L t)
  rw [arc,hi,ht]
  exact mul_div_cancel₀ _ (nz hw)

variable {w v x : ℂ} {n : ℕ}

theorem boundary_regular (b : Collar K f F H r) (e : Expands H n) (hu : ‖u‖ = 1) :
    deriv H u ≠ 0 := by
  intro hz
  have ht := e.bound _ hu
  cases n with
  | zero =>
    simp [rate,iterate_zero,div_self (nz hu)] at ht
  | succ n =>
    have hd : deriv (H^[n+1]) u = 0 := by
      rw [iterate_succ,deriv_comp _ (b.regular (b.circle _ hu) n).1.differentiableAt
        (b.hol _ hu).differentiableAt,hz,mul_zero]
    unfold rate at ht; rw [hd] at ht; norm_num at ht

theorem boundary_inverse (b : Collar K f F H r) (e : Expands H n) (hu : ‖u‖ = 1) :
    ∃ g : ℂ → ℂ, Tendsto g (𝓝[unitBall] H u) (𝓝 u) ∧
      ∀ᶠ z in 𝓝[unitBall] H u, g z ∈ outerBand r ∧ H (g z) = z := by
  have ha := b.hol u hu
  have hd := boundary_regular b e hu
  let g := ha.hasStrictDerivAt.localInverse H (deriv H u) u hd
  have hl : ∀ᶠ z in 𝓝 u, g (H z) = z := ha.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ z in 𝓝 (H u), H (g z) = z := ha.hasStrictDerivAt.eventually_right_inverse hd
  have hg : AnalyticAt ℂ g (H u) := ha.analyticAt_localInverse hd
  have ht : Tendsto g (𝓝 (H u)) (𝓝 u) := by simpa only [hl.self_of_nhds] using hg.continuousAt.tendsto
  have hn : ∀ᶠ z in 𝓝 (H u), r < ‖g z‖ :=
    ht.norm.eventually (lt_mem_nhds (hu.symm ▸ b.lt))
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp
    (hr.and (hn.and hg.eventually_analyticAt) : ∀ᶠ _ in 𝓝 (H u), _)
  have := unit_ne hu
  obtain ⟨y,hb,hy,hw⟩ := ((band_near b.lt hu).and
    ((hl.filter_mono nhdsWithin_le_nhds).and
      ((b.into hu).eventually (eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (H u) hδ) : ∀ᶠ z in 𝓝[unitBall] H u, z ∈ ball (H u) δ))))).exists
  have hc := ((convex_ball (H u) δ).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hm : ContinuousOn (fun z => ‖g z‖) (ball (H u) δ ∩ unitBall) :=
    fun z hz => (hi hz.1).2.2.continuousAt.norm.continuousWithinAt
  refine ⟨g, ht.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (H u) hδ)] with z hz hz'
  refine ⟨⟨(hi hz').2.1,?_⟩,(hi hz').1⟩
  by_contra! hle
  obtain ⟨a,hs,he⟩ := hc.intermediate_value
    (show H y ∈ ball (H u) δ ∩ unitBall from ⟨hw.2,hw.1⟩) ⟨hz',hz⟩ hm
    (show (1:ℝ) ∈ Icc ‖g (H y)‖ ‖g z‖ from ⟨by rw [hy]; exact hb.2.le,hle⟩)
  have ht' := b.circle _ he
  rw [(hi hs.1).1] at ht'
  exact ht'.not_lt (by simpa [unitBall,mem_ball] using hs.2)

theorem boundary_pair (b : Collar K f F H r) (e : Expands H n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : H u = H v) : u = v ∨ u = -v := by
  obtain ⟨g,hg,hl⟩ := boundary_inverse b e hu
  obtain ⟨j,hj,hr⟩ := boundary_inverse b e hv
  rw [← he] at hj hr
  have ht : ∀ᶠ z in 𝓝[unitBall] H u, g z = j z ∨ g z = -j z :=
    (hl.and hr).mono (fun z hz => b.pair _ hz.1.1 _ hz.2.1 (hz.1.2.trans hz.2.2.symm))
  have := unit_ne (b.circle _ hu)
  by_contra! hn
  have h1 := (hg.sub hj).eventually_ne (sub_ne_zero.mpr hn.1)
  have h2 := (hg.sub hj.neg).eventually_ne (sub_ne_zero.mpr hn.2)
  obtain ⟨z,hz,h3,h4⟩ := (ht.and (h1.and h2)).exists
  exact hz.elim (fun h => h3 (sub_eq_zero.mpr h)) (fun h => h4 (sub_eq_zero.mpr h))

theorem lift_order (b : Collar K f F H r) (e : Expands H n)
    {G : ℝ → ℝ} (hw : ‖w‖ = 1) (hg : Continuous G)
    (he : ∀ t, arc w (G t) = H (arc w t)) :
    Monotone G ∧ StrictMono (fun t => G^[n] t - t) := by
  have hd := fun t => lift_rate hw hg he t (b.hol _ (arc_unit hw t)).differentiableAt
  constructor
  · apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    have hh := radial_rate (n := 0) (arc_unit hw t) (b.circle _ (arc_unit hw t))
      (b.hol _ (arc_unit hw t)).differentiableAt (by
        filter_upwards [band_near b.lt (arc_unit hw t)] with z hz
        rw [pow_zero]
        exact le_of_lt (by simpa [unitBall,mem_ball] using b.inner hz))
    exact_mod_cast hh
  · have hs : Semiconj (arc w) G H := he
    apply strictMono_of_deriv_pos
    intro t
    rw [((lift_rate hw (hg.iterate n) (hs.iterate_right n) t
      (b.regular (arc_unit hw t) n).1.differentiableAt).fun_sub (hasDerivAt_id' t)).deriv]
    linarith [e.bound _ (arc_unit hw t)]

open Real (pi_pos)

theorem short_arc {s t : ℝ} (hw : ‖w‖ = 1) (hl : s < t) (hu : t-s < Real.pi) :
    arc w t ≠ arc w s ∧ arc w t ≠ -arc w s := by
  have he : Complex.exp (((t-s : ℝ):ℂ)*I) ≠ 1 ∧
      Complex.exp (((t-s : ℝ):ℂ)*I) ≠ -1 := by
    have hh := Complex.log_exp (x := ((t-s : ℝ):ℂ)*I)
      (by simp;linarith [pi_pos]) (by simpa using hu.le)
    constructor
    · intro h
      rw [h,Complex.log_one] at hh
      have hi := congrArg Complex.im hh
      simp at hi
      linarith
    · intro h
      rw [h,Complex.log_neg_one] at hh
      have hi := congrArg Complex.im hh
      simp at hi
      linarith
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub] at he
  unfold arc
  rw [← mul_neg]
  constructor
  · intro h
    exact he.1 ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr (mul_left_cancel₀ (nz hw) h))
  · intro h
    apply he.2
    rw [div_eq_iff (Complex.exp_ne_zero _),neg_one_mul]
    exact mul_left_cancel₀ (nz hw) h

theorem short_image (b : Collar K f F H r) (e : Expands H n)
    {G : ℝ → ℝ} (hw : ‖w‖ = 1) (hg : Continuous G)
    (he : ∀ t, arc w (G t) = H (arc w t)) {s t : ℝ} (hi : t-s < Real.pi) :
    G t - G s < 2*Real.pi := by
  by_contra! hle
  have hm := (lift_order b e hw hg he).1
  have hst : s < t := by
    by_contra! h
    linarith [hm h,pi_pos]
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hst.le hg.continuousOn
    (show G s + 2*Real.pi ∈ Icc (G s) (G t) from ⟨by linarith [pi_pos],by linarith⟩)
  have hsy : s < y := lt_of_le_of_ne hy.1 (by
    intro heq
    rw [← heq] at hy'
    linarith [pi_pos])
  have hc : H (arc w y) = H (arc w s) := by
    rw [← he, ← he, hy',arc,arc,ofReal_add,add_mul,Complex.exp_add,ofReal_mul,ofReal_ofNat,
      Complex.exp_two_pi_mul_I,mul_one]
  have hh := short_arc hw hsy (by linarith [hy.2])
  exact (boundary_pair b e (arc_unit hw _) (arc_unit hw _) hc).elim hh.1 hh.2

theorem lift_moves {G : ℝ → ℝ} (hg : Monotone G) (hp : StrictMono (fun t => G^[n] t - t))
    (h0 : G 0 = 0) : (∀ t, 0 < t → t < G t) ∧ (∀ t, t < 0 → G t < t) := by
  have he : G^[n] 0 = 0 := (show IsFixedPt G 0 from h0).iterate n
  constructor
  · intro t ht
    by_contra! hl
    have hi : G^[n] t ≤ t := hg.antitone_iterate_of_map_le hl (Nat.zero_le n)
    have hh : G^[n] 0 - 0 < G^[n] t - t := hp ht
    linarith
  · intro t ht
    by_contra! hl
    have hi : t ≤ G^[n] t := hg.monotone_iterate_of_le_map hl (Nat.zero_le n)
    have hh : G^[n] t - t < G^[n] 0 - 0 := hp ht
    linarith

/-- A short forward invariant family containing a fixed access cannot wrap
around either end of the chosen real lift. -/
theorem no_wrap {G : ℝ → ℝ} (hw : ‖w‖ = 1) (h0 : G 0 = 0)
    (hs : ∀ s t, t-s < Real.pi → G t - G s < 2*Real.pi)
    (hm : (∀ t, 0 < t → t < G t) ∧ (∀ t, t < 0 → G t < t))
    {s t : ℝ} (he : arc w (G t) = arc w s) (ht : |t| < Real.pi) (hl : |t-s| < Real.pi) :
    G t = s := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ (nz hw) he)
  have hr : G t = s + k * (2*Real.pi) := by
    have hi := congrArg Complex.im hk
    simpa using hi
  obtain ⟨ht1,ht2⟩ := abs_lt.mp ht
  obtain ⟨hl1,hl2⟩ := abs_lt.mp hl
  rcases lt_trichotomy k 0 with hn|hn|hn
  · have hh : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have he' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*Real.pi by positivity)
    have ha := hm.1 s (by linarith [hs t 0 (by linarith)])
    linarith [hs t s (by linarith)]
  · simpa [hn] using hr
  · have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have he' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*Real.pi by positivity)
    have ha := hm.2 s (by linarith [hs 0 t (by linarith)])
    linarith [hs s t hl2]

def Short (S : Set ℂ) (w : ℂ) := ∃ T : Set ℝ, 0 ∈ T ∧
  (∀ a ∈ T, ∀ b ∈ T, |a-b| < Real.pi) ∧ arc w '' T = S

/-- The lift preserves the bounded set of representatives. Iterating
the expansion rules out every displacement from the fixed direction. -/
theorem short_singleton (b : Collar K f F H r) (e : Expands H n)
    {S : Set ℂ} (hw : ‖w‖ = 1) (hf : H w = w) (hs : Short S w)
    (hi : MapsTo H S S) : ∀ z ∈ S, z = w := by
  obtain ⟨T,ht,hb,rfl⟩ := hs
  obtain ⟨G,hg,h0,he⟩ := circle_lift b hw hf
  obtain ⟨hm,hp⟩ := lift_order b e hw hg he
  have hh := lift_moves hm hp h0
  have hl : ∀ t ∈ T, |t| < Real.pi := fun t h => by simpa using hb _ h _ ht
  have him : MapsTo G T T := by
    intro t h
    obtain ⟨s,hS,hs⟩ := hi (mem_image_of_mem (arc w) h)
    rw [no_wrap hw h0 (fun _ _ h' => short_image b e hw hg he h') hh
      ((he t).trans hs.symm) (hl t h) (hb _ h _ hS)]
    exact hS
  have hc : MapsTo G (closure T) (closure T) := him.closure hg
  have hne : T.Nonempty := ⟨_,ht⟩
  have hu : BddAbove T := ⟨Real.pi, fun t h => (abs_lt.mp (hl t h)).2.le⟩
  have hd : BddBelow T := ⟨-Real.pi, fun t h => (abs_lt.mp (hl t h)).1.le⟩
  rintro _ ⟨t,h,rfl⟩
  rcases lt_trichotomy t 0 with hn|hn|hn
  · have hx := hh.2 (sInf T) ((csInf_le hd h).trans_lt hn)
    exact (hx.not_ge (closure_minimal (s := T) (t := Ici (sInf T))
      (fun _ ha => csInf_le hd ha) isClosed_Ici (hc (csInf_mem_closure hne hd)))).elim
  · rw [hn,arc_zero]
  · have hx := hh.1 (sSup T) (hn.trans_le (le_csSup hu h))
    exact (hx.not_ge (closure_minimal (s := T) (t := Iic (sSup T))
      (fun _ ha => le_csSup hu ha) isClosed_Iic (hc (csSup_mem_closure hne hu)))).elim

end LeanLibrary.SatelliteSimplicity
