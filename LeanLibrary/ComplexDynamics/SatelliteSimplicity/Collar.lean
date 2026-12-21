module

public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Result
public import LeanLibrary.ComplexDynamics.NonDividingAccess.Result
public import LeanLibrary.ComplexDynamics.ConjugateTraces.Result

/-!
# Analytic extension and expansion in the exterior coordinate
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteSimplicity

open Complex Function Filter Set Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent LeanLibrary.ReflectedParts LeanLibrary.ConjugateTraces
open LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.RadialAccess LeanLibrary.ExteriorApproaches LeanLibrary.NonDividingAccess
open LeanLibrary.DecreasingContinua LeanLibrary.ReturnFilledSet

variable {F H P N : ℂ → ℂ} {r : ℝ} {u z : ℂ}

theorem band_near (hr : r < 1) (hu : ‖u‖ = 1) :
    ∀ᶠ z in 𝓝[unitBall] u, z ∈ outerBand r := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const continuous_norm).mem_nhds (show r < ‖u‖ from hu.symm ▸ hr)),
    self_mem_nhdsWithin] with z hz ht
  exact ⟨hz, by simpa [unitBall, mem_ball] using ht⟩

theorem unit_closed (hu : ‖u‖ = 1) : u ∈ closedBall (0 : ℂ) 1 := by
  simpa [mem_closedBall] using hu.le

theorem unit_ne (hu : ‖u‖ = 1) : NeBot (𝓝[unitBall] u) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, unitBall, closure_ball (0 : ℂ) one_ne_zero]
  exact unit_closed hu

theorem boundary_negative (h : SplitOn F P N r) (hu : ‖u‖ = 1) :
    AnalyticAt ℂ N u :=
  h.outer _ (by simp [mem_closedBall, hu, h.below])

/-- Reflection on an annulus from only radial modulus control uniform at
each boundary point. Split both the map and its reciprocal. -/
theorem reflect_band (hr : 0 < r) (ht : r < 1)
    (ha : AnalyticOnNhd ℂ H (outerBand r)) (hn : ∀ z ∈ outerBand r, H z ≠ 0)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → Tendsto (fun z => ‖H z‖) (𝓝[unitBall] u) (𝓝 1)) :
    ∃ B : ℂ → ℂ, EqOn B H (outerBand r) ∧ ∀ u : ℂ, ‖u‖ = 1 →
      AnalyticAt ℂ B u ∧ ‖B u‖ = 1 := by
  obtain ⟨P,N,h⟩ := split_collar hr ht ha.differentiableOn
  obtain ⟨Q,M,k⟩ := split_collar (F := fun z => (H z)⁻¹) hr ht
    (fun z hz => ((ha z hz).inv (hn z hz)).differentiableAt.differentiableWithinAt)
  have he : MatchingTraces (fun z => P z - mirrorPart M z) (fun z => Q z - mirrorPart N z) := by
    intro u hu
    have hc : Tendsto (fun z => H z - conj ((H z)⁻¹)) (𝓝[unitBall] u) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht' := (hl u hu).pow 2
      have hh := (ht'.sub_const (1:ℝ)).norm.div (hl u hu) one_ne_zero
      norm_num at hh
      refine hh.congr' ?_
      filter_upwards [band_near ht hu] with z hz
      have h0 := hn z hz
      have ha' : H z - conj ((H z)⁻¹) = (((‖H z‖^2 - 1 : ℝ) : ℂ)) / conj (H z) := by
        rw [map_inv₀, eq_div_iff (by simpa using h0), sub_mul, inv_mul_cancel₀ (by simpa using h0),
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [ha', norm_div, Complex.norm_conj, Complex.norm_real]
      simp
    have hm := (((mirror_across k _ (unit_closed hu)).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := unitBall))).sub (((Complex.continuous_conj.tendsto _).comp
        (boundary_negative k hu).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    have hN := ((boundary_negative h hu).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := unitBall))).sub (((Complex.continuous_conj.tendsto _).comp
        (mirror_across h _ (unit_closed hu)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    have hh := (hc.sub hm).sub hN
    simp only [mirror_at_unit M hu, mirror_at_unit N hu, starRingEnd_self_apply, sub_self] at hh
    refine hh.congr' ?_
    filter_upwards [band_near ht hu] with z hz
    dsimp only [comp_apply]
    have hi : (H z)⁻¹ = Q z + M z := k.sum z hz
    rw [hi, h.sum z hz, map_add, map_sub]
    ring
  obtain ⟨a,b,hab⟩ := conjugate_traces
    (fun z hz => (h.inner z hz).sub (mirror_across k z (ball_subset_closedBall hz)))
    (fun z hz => (k.inner z hz).sub (mirror_across h z (ball_subset_closedBall hz))) he
  let B := fun z => a + mirrorPart M z + N z
  have eq : EqOn B H (outerBand r) := by
    intro z hz
    have hi := (hab z (by simpa [unitBall,mem_ball] using hz.2)).1
    rw [h.sum z hz]
    exact congrArg (· + N z) (sub_eq_iff_eq_add.mp hi).symm
  refine ⟨B,eq,fun u hu => ?_⟩
  have ha' : AnalyticAt ℂ B u := (analyticAt_const.add
    (mirror_across k _ (unit_closed hu))).add (boundary_negative h hu)
  have := unit_ne hu
  exact ⟨ha', tendsto_nhds_unique
    (ha'.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    ((hl u hu).congr' ((band_near ht hu).mono fun z hz => congrArg norm (eq hz).symm))⟩

/-- The properties of the critical-point phase used for external dynamics. -/
structure Restriction (F : ℂ → ℂ) (D K : Set ℂ) : Prop where
  entire : Differentiable ℂ F
  opened : IsOpen D
  bounded : Bornology.IsBounded D
  buffer : ∀ z ∈ closure D, F z ∈ closure D → z ∈ D
  core : K = staysIn F D
  symmetric : SymmetricSet K
  fibers : ∀ z ∈ D, ∀ w ∈ D, F z = F w → z = w ∨ z = -w

variable {D K : Set ℂ} {f : ℂ → ℂ}

theorem Restriction.inside (h : Restriction F D K) : K ⊆ D := by
  rw [h.core]
  exact fun _ hz => hz 0

theorem Restriction.forward (h : Restriction F D K) : MapsTo F K K := by
  rw [h.core]
  exact fun _ hz i => by rw [← iterate_succ_apply]; exact hz (i+1)

theorem Restriction.away (h : Restriction F D K) (hz : z ∉ K) (hd : z ∈ D) : F z ∉ K := by
  rw [h.core] at hz ⊢
  intro hi
  apply hz
  rintro (_|i)
  · exact hd
  · rw [iterate_succ_apply]; exact hi i

def collarMap (K : Set ℂ) (f F : ℂ → ℂ) (z : ℂ) :=
  outerCoord f (F (outerPoint K f z))

structure Collar (K : Set ℂ) (f F H : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  eq : EqOn H (collarMap K f F) (outerBand r)
  hol : ∀ u : ℂ, ‖u‖ = 1 → AnalyticAt ℂ H u
  circle : ∀ u : ℂ, ‖u‖ = 1 → ‖H u‖ = 1
  inner : MapsTo H (outerBand r) unitBall
  pair : ∀ z ∈ outerBand r, ∀ w ∈ outerBand r, H z = H w → z = w ∨ z = -w

theorem make_collar (h : Restriction F D K) (p : OuterMap K f) :
    ∃ H r, Collar K f F H r := by
  obtain ⟨r,hr,ht,hd⟩ := outer_band_exists p h.opened h.inside
  have ho : MapsTo (F ∘ outerPoint K f) (outerBand r) Kᶜ := fun _ hz =>
    h.away (point_spec p (band_punctured hr hz)).1 (hd hz)
  have he : MapsTo (collarMap K f F) (outerBand r) puncturedBall :=
    fun _ hz => (point_inside p (ho hz)).1
  have ha : AnalyticOnNhd ℂ (collarMap K f F) (outerBand r) := fun z hz =>
    (coordinate_analytic p _ (ho hz)).comp
      ((h.entire.analyticAt _).comp (point_analytic p _ (band_punctured hr hz)))
  have hl : ∀ u : ℂ, ‖u‖ = 1 →
      Tendsto (fun z => ‖collarMap K f F z‖) (𝓝[unitBall] u) (𝓝 1) := by
    intro u hu
    apply tendsto_order.mpr
    constructor
    · intro a ha'
      obtain ⟨U,huo,hku,hb⟩ := outer_avoid_disk p ha'
      obtain ⟨s,_,hs,hm⟩ := outer_band_exists p (huo.preimage h.entire.continuous)
        (fun _ hz => hku (h.forward hz))
      filter_upwards [band_near ht hu, band_near hs hu] with z hz hw
      exact hb _ (hm hw) (ho hz)
    · intro a ha'
      filter_upwards [band_near ht hu] with z hz
      exact lt_trans (by simpa [unitBall,mem_ball] using (he hz).1 : ‖collarMap K f F z‖ < 1) ha'
  obtain ⟨B,hb,hc⟩ := reflect_band hr ht ha (fun _ hz => (he hz).2) hl
  refine ⟨B,r,hr,ht,hb,fun _ hu => (hc _ hu).1,fun _ hu => (hc _ hu).2,
    fun z hz => (hb hz).symm ▸ (he hz).1,?_⟩
  intro z hz w hw heq
  have H := (outer_coordinates p).2.injOn (ho hz) (ho hw)
    ((hb hz).symm.trans (heq.trans (hb hw)))
  have hn : -w ∈ outerBand r := by simpa [outerBand] using hw
  rcases h.fibers _ (hd hz) _ (hd hw) H with hi | hi
  · exact Or.inl ((outer_coordinates p).1.injOn (band_punctured hr hz) (band_punctured hr hw) hi)
  · exact Or.inr ((outer_coordinates p).1.injOn (band_punctured hr hz) (band_punctured hr hn)
      (hi.trans (outer_odd p h.symmetric (band_punctured hr hw)).symm))

/-! ## A maximum principle on iterated physical domains -/

open Classical in
def radius (K : Set ℂ) (f : ℂ → ℂ) (w : ℂ) := if w ∈ K then (1:ℝ) else ‖outerCoord f w‖

theorem radius_out (hz : z ∉ K) : radius K f z = ‖outerCoord f z‖ := by
  simp [radius,hz]

theorem radius_in (hz : z ∈ K) : radius K f z = 1 := by simp [radius,hz]

theorem radius_bounds (p : OuterMap K f) (z : ℂ) : 0 < radius K f z ∧ radius K f z ≤ 1 := by
  by_cases hz : z ∈ K
  · rw [radius_in hz]; simp
  rw [radius_out hz]
  have hi := (point_inside p hz).1
  exact ⟨norm_pos_iff.mpr hi.2, (by simpa [unitBall,mem_ball] using hi.1 : ‖outerCoord f z‖ < 1).le⟩

theorem radius_cont (p : OuterMap K f) : Continuous (radius K f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ K
  · rw [ContinuousAt, radius_in hz]
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨U,ho,hi,he⟩ := outer_avoid_disk p ha
      filter_upwards [ho.mem_nhds (hi hz)] with w hw
      by_cases hk : w ∈ K
      · rwa [radius_in hk]
      rw [radius_out hk]
      exact he _ hw hk
    · exact fun a ha => Eventually.of_forall fun w => (radius_bounds p w).2.trans_lt ha
  exact (coordinate_analytic p z hz).continuousAt.norm.congr
    ((p.continuum.compact.isClosed.isOpen_compl.eventually_mem hz).mono
      fun _ hw => (radius_out hw).symm)

def stage (F : ℂ → ℂ) (D : Set ℂ) (n : ℕ) :=
  {z | ∀ i ≤ n, F^[i] z ∈ closure D}

theorem stage_inside {n : ℕ} (h : Restriction F D K) (hz : z ∈ stage F D n)
    {i : ℕ} (hi : i < n) : F^[i] z ∈ D :=
  h.buffer _ (hz i hi.le) (by rw [← iterate_succ_apply' F i]; exact hz (i+1) hi)

theorem stage_compact (h : Restriction F D K) (n : ℕ) : IsCompact (stage F D n) := by
  refine h.bounded.isCompact_closure.of_isClosed_subset ?_ (fun z hz => hz 0 (Nat.zero_le n))
  simp only [stage, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_closure.preimage (h.entire.continuous.iterate i)

theorem stage_interior {n : ℕ} (h : Restriction F D K) (hz : z ∈ stage F D n)
    (hi : F^[n] z ∈ D) : z ∈ interior (stage F D n) := by
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ w in 𝓝 z, ∀ i ∈ Iic n, F^[i] w ∈ D := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro i hi'
    apply (h.entire.continuous.iterate i).continuousAt.eventually
    exact h.opened.eventually_mem ((lt_or_eq_of_le (mem_Iic.mp hi')).elim
      (fun hi' => stage_inside h hz hi') (fun e => e.symm ▸ hi))
  exact he.mono fun w hw i hi' => subset_closure (hw i hi')

theorem stage_out {n : ℕ} (h : Restriction F D K) (hz : z ∈ stage F D n)
    (hk : z ∉ K) : F^[n] z ∉ K := by
  suffices ∀ i ≤ n, F^[i] z ∉ K from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => hk
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply']
    exact h.away (ih (by omega)) (stage_inside h hz hi)

theorem deep_stage (h : Restriction F D K) (p : OuterMap K f) :
    ∃ n : ℕ, ∀ z ∈ frontier (stage F D n), radius K f (F^[n] z) ≤ radius K f z ^ 2 := by
  obtain ⟨r,_,hr,hd⟩ := outer_band_exists p h.opened h.inside
  have ha : Antitone (stage F D) := fun _ _ hab _ hz i hi => hz i (hi.trans hab)
  have he : (⋂ n, stage F D n) ⊆ {w | r < radius K f w ^ 2} := by
    intro w hw
    have hk : w ∈ K := by
      rw [h.core]
      exact fun i => stage_inside h (mem_iInter.mp hw (i+1)) (Nat.lt_succ_self i)
    simp [radius_in hk, hr]
  obtain ⟨n,hn⟩ := nested_neighborhood ha (stage_compact h)
    (isOpen_lt continuous_const ((radius_cont p).pow 2)) he
  refine ⟨n,fun z hz => ?_⟩
  have hs : z ∈ stage F D n := (stage_compact h n).isClosed.frontier_subset hz
  have ho : F^[n] z ∉ D := fun hi => hz.2 (stage_interior h hs hi)
  apply le_trans _ (le_of_lt (hn hs : r < radius K f z ^ 2))
  have hk : F^[n] z ∉ K := fun hi => ho (h.inside hi)
  rw [radius_out hk]
  by_contra! hlt
  obtain ⟨hp,he⟩ := point_inside p hk
  have hm := hd (show outerCoord f (F^[n] z) ∈ outerBand r from
    ⟨hlt,by simpa [unitBall,mem_ball] using hp.1⟩)
  exact ho (he ▸ hm)

/-- Apply the maximum principle to the quotient of exterior coordinates.
On the small filled set the continuous quotient of the radii equals one. -/
theorem power_bound (h : Restriction F D K) (p : OuterMap K f) :
    ∃ n : ℕ, ∀ z ∈ stage F D n, radius K f (F^[n] z) ≤ radius K f z ^ 2 := by
  obtain ⟨n,hn⟩ := deep_stage h p
  let R := fun z => radius K f (F^[n] z) / radius K f z ^ 2
  have hc : Continuous R := ((radius_cont p).comp (h.entire.continuous.iterate n)).div
    ((radius_cont p).pow 2) (fun z => pow_ne_zero _ (radius_bounds p z).1.ne')
  let B := fun z => outerCoord f (F^[n] z) / outerCoord f z ^ 2
  have he : ∀ z ∈ stage F D n, 1 < R z → DifferentiableAt ℂ B z ∧ ‖B z‖ = R z := by
    intro w hw hr
    have hk : w ∉ K := by
      intro hi
      simp only [R,radius_in (f := f) hi,one_pow,div_one] at hr
      exact hr.not_ge (radius_bounds p _).2
    have ht := stage_out h hw hk
    refine ⟨(((coordinate_analytic p _ ht).differentiableAt).comp w
      (h.entire.iterate n w)).div (((coordinate_analytic p w hk).differentiableAt).pow 2)
        (pow_ne_zero _ (point_inside p hk).1.2), ?_⟩
    simp only [B, R, radius_out hk, radius_out ht, norm_div, norm_pow]
  refine ⟨n,fun z hz => ?_⟩
  apply (div_le_one (pow_pos (radius_bounds p _).1 2)).mp
  change R z ≤ 1
  by_contra! hlt
  obtain ⟨b,hb,hbz⟩ := exists_between hlt
  let A := stage F D n ∩ {w | b < R w}
  have hs : ∀ w ∈ closure A, w ∈ stage F D n ∧ b ≤ R w :=
    fun _ hw => (closure_minimal (show A ⊆ stage F D n ∩ {w | b ≤ R w} from fun _ h => ⟨h.1, le_of_lt (show b < R _ from h.2)⟩)
      ((stage_compact h n).isClosed.inter (isClosed_le continuous_const hc))) hw
  have hi : ∀ w ∈ closure A, w ∈ interior (stage F D n) := by
    intro w hw
    obtain ⟨hw',hh⟩ := hs w hw
    by_contra hm
    exact (hb.trans_le hh).not_ge ((div_le_one (pow_pos (radius_bounds p w).1 2)).mpr
      (hn w ⟨subset_closure hw',hm⟩))
  have hd : ∀ w ∈ closure A, DifferentiableAt ℂ B w ∧ ‖B w‖ = R w :=
    fun w hw => he w (hs w hw).1 (hb.trans_le (hs w hw).2)
  have hc' : DiffContOnCl ℂ B A :=
    ⟨fun _ hw => (hd _ (subset_closure hw)).1.differentiableWithinAt,
      fun _ hw => (hd _ hw).1.continuousAt.continuousWithinAt⟩
  have hf : ∀ w ∈ frontier A, ‖B w‖ ≤ b := by
    intro w hw
    rw [(hd w hw.1).2]
    by_contra! hh
    exact hw.2 (mem_interior_iff_mem_nhds.mpr
      (inter_mem (mem_interior_iff_mem_nhds.mp (hi _ hw.1)) ((isOpen_lt continuous_const hc).mem_nhds hh)))
  have hz' : z ∈ closure A := subset_closure ⟨hz,hbz⟩
  exact hbz.not_ge ((hd _ hz').2 ▸ Complex.norm_le_of_forall_mem_frontier_norm_le
    ((stage_compact h n).isBounded.subset inter_subset_left) hc' hf hz' : R z ≤ b)

theorem Collar.regular (b : Collar K f F H r) (hu : ‖u‖ = 1) (n : ℕ) :
    AnalyticAt ℂ (H^[n]) u ∧ ‖H^[n] u‖ = 1 := by
  induction n with
  | zero => exact ⟨analyticAt_id,hu⟩
  | succ n ih =>
    rw [iterate_succ']
    exact ⟨(b.hol _ ih.2).comp ih.1,b.circle _ ih.2⟩

theorem Collar.into (b : Collar K f F H r) (hu : ‖u‖ = 1) :
    Tendsto H (𝓝[unitBall] u) (𝓝[unitBall] H u) :=
  tendsto_nhdsWithin_iff.mpr ⟨(b.hol _ hu).continuousAt.continuousWithinAt,
    (band_near b.lt hu).mono fun _ hz => b.inner hz⟩

theorem orbit_near (h : Restriction F D K) (p : OuterMap K f)
    (b : Collar K f F H r) (hu : ‖u‖ = 1) (n : ℕ) :
    ∀ᶠ z in 𝓝[unitBall] u, outerPoint K f z ∈ stage F D n ∧
      F^[n] (outerPoint K f z) = outerPoint K f (H^[n] z) ∧ H^[n] z ∈ puncturedBall := by
  induction n generalizing u with
  | zero =>
    obtain ⟨s,hs,ht,hd⟩ := outer_band_exists p h.opened h.inside
    filter_upwards [band_near ht hu] with z hz
    refine ⟨?_,rfl,band_punctured hs hz⟩
    rintro i hi
    have := Nat.eq_zero_of_le_zero hi
    subst i
    exact subset_closure (hd hz)
  | succ n ih =>
    obtain ⟨s,hs,ht,hd⟩ := outer_band_exists p h.opened h.inside
    filter_upwards [band_near ht hu,band_near b.lt hu,
      (b.into hu).eventually (ih (b.circle _ hu))] with z hz hz' hw
    have he : outerPoint K f (H z) = F (outerPoint K f z) := by
      rw [b.eq hz']
      exact (point_inside p (h.away (point_spec p (band_punctured hs hz)).1 (hd hz))).2
    refine ⟨?_,?_,hw.2.2⟩
    · rintro (_|i) hi
      · exact subset_closure (hd hz)
      · rw [iterate_succ_apply,← he]
        exact hw.1 i (Nat.le_of_succ_le_succ hi)
    · rw [iterate_succ_apply,iterate_succ_apply H,← he,hw.2.1]

/-- A single iterate expands at every boundary point. The integer may
depend on the pair of physical domains. -/
theorem collar_power (h : Restriction F D K) (p : OuterMap K f)
    (b : Collar K f F H r) :
    ∃ n : ℕ, ∀ u : ℂ, ‖u‖ = 1 →
      ∀ᶠ z in 𝓝[unitBall] u, ‖H^[n] z‖ ≤ ‖z‖ ^ 2 := by
  obtain ⟨n,hn⟩ := power_bound h p
  refine ⟨n,fun u hu => ?_⟩
  filter_upwards [orbit_near h p b hu n,band_near b.lt hu] with z hz hw
  obtain ⟨hy,he⟩ := point_spec p hz.2.2
  obtain ⟨ht,hi⟩ := point_spec p (band_punctured b.pos hw)
  have hc := hn _ hz.1
  rwa [hz.2.1,radius_out hy,radius_out ht,he,hi] at hc

end LeanLibrary.SatelliteSimplicity
