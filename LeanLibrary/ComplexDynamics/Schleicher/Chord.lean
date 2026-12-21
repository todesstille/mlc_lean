module

public import LeanLibrary.ComplexDynamics.Schleicher.TowerFiber

/-! Lifting the two endpoints of a periodic characteristic chord through
the complement of its own gap. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier LeanLibrary.FiniteCutCore
open LeanLibrary.FiniteSeparation LeanLibrary.CriticalVisits
variable {K E C : Set ℂ}
open LeanLibrary.MovingReturnBoundary LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.ReturnMembership
open LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ExteriorLogarithm
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait LeanLibrary.RationalAttachments
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {S : ∀ i, LevelSector p B' θ roots i}
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeComponents
open LeanLibrary.RayPersistence

open LeanLibrary.OutsideGap LeanLibrary.FarAsymptotic LeanLibrary.AngleItinerary
open LeanLibrary.SectorProbe LeanLibrary.ExteriorSector LeanLibrary.OrientedSectors
open LeanLibrary.PeriodicDirections
variable {t s A B'₀ l r' δ' : ℝ} {g : ℂ → ℂ}
open LeanLibrary.WindowPullback LeanLibrary.WindowFrontier LeanLibrary.ExternalApproximants
variable {j k : ℕ} {e f q : ℝ}

theorem lifted_root (hu : ‖u‖ = 1) (hs : u^2 = direction s)
    (hl : s < l) (hr : l < s+1) :
    u * angularRoot (direction l) u = -I * direction ((s-l)/2) := by
  have hn := root_target (direction_norm l) hu (by rw [hs]; exact arc_end_distinct hl hr)
  have he := (witness_square hs (angle_ratio s l)).trans
    (angular_root_sq (direction_norm l) hu).symm
  have h := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by
    intro ht
    have hh := left_sign hu hl hr sign_formula
    rw [ht,mul_neg,neg_re] at hh
    linarith [angular_root_positive hu hn])
  rw [← h,witnessRoot,mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))]

/-- Endpoints written in either order. The lifted angles lie strictly
between 0 and 1, so that the gap cannot contain the cusp direction. -/
structure Chord (e f : ℝ) : Prop where
  left : e ∈ Ioo (0:ℝ) 1
  right : f ∈ Ioo (0:ℝ) 1
  distinct : e ≠ f
  narrow : |f-e| < 1/2
  symbols : ∀ l ∈ Ioo (min e f) (max e f),
    sameItinerary (direction l) (direction e) (direction f)
  avoid : ∀ i, ∀ l ∈ Ioo (min e f) (max e f),
    direction l ≠ squareIter i (direction e) ∧ direction l ≠ squareIter i (direction f)

namespace Chord

theorem swap (h : Chord e f) : Chord f e := by
  refine ⟨h.right,h.left,Ne.symm h.distinct,by rw [abs_sub_comm]; exact h.narrow,?_,?_⟩
  · rw [min_comm,max_comm]
    exact fun l hl i => (h.symbols l hl i).symm
  · rw [min_comm,max_comm]
    exact fun i l hl => (h.avoid i l hl).symm

theorem step (h : Chord e f) (hs : s ∈ Icc (max e f-1) (min e f))
    (ht : t ∈ Icc (max e f-1) (min e f))
    (hu : squareIter (i+1) (direction e) = direction s)
    (hv : squareIter (i+1) (direction f) = direction t) :
    squareIter i (direction f) = direction ((t-s)/2) * squareIter i (direction e) := by
  obtain ⟨l,hl,hr⟩ := exists_between (min_lt_max.mpr h.distinct)
  simp only [← angle_power,angle_next,angle_double] at hu hv ⊢
  have h₁ := lifted_root (direction_norm _) hu (hs.2.trans_lt hl) (by linarith [hs.1])
  have h₂ := lifted_root (direction_norm _) hv (ht.2.trans_lt hl) (by linarith [ht.1])
  have he := h.symbols l ⟨hl,hr⟩ i
  rw [← angle_power,← angle_power] at he
  rw [← he] at h₂
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by
    rw [angular_unit (direction_norm l) (direction_norm _)]; exact one_ne_zero :
    ‖angularRoot (direction l) (direction (angleAfter i e))‖ ≠ 0))
  rw [h₂,mul_assoc,h₁,show (t-l)/2 = (t-s)/2+(s-l)/2 by ring,angle_product]
  ring

end Chord

private theorem short_equal (hs : |s| < 1-q) (ht : |t| < q)
    (he : direction s = direction t) : s = t := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  obtain ⟨hl',hr'⟩ := abs_lt.mp ht
  rcases lt_trichotomy s t with h|h|h
  · exact (arc_end_distinct h (by linarith) he).elim
  · exact h
  · exact (arc_end_distinct h (by linarith) he.symm).elim

namespace Chord

theorem lifts (h : Chord e f) (i : ℕ) :
    ∃ s ∈ Icc (max e f-1) (min e f), squareIter i (direction e) = direction s := by
  obtain ⟨s,⟨hs,ht⟩,he⟩ := lift_angle (angleAfter i e) (max e f-1)
  rw [angle_power] at he
  exact ⟨s,⟨hs,le_of_not_gt (fun hl =>
    (h.avoid i s ⟨hl,by linarith⟩).1 he)⟩,he.symm⟩

/-- The gap width is a lower bound for the shorter angular distance
between the endpoints of every forward image of the chord. -/
theorem shortest (h : Chord e f) (i : ℕ) {l : ℝ}
    (he : squareIter i (direction f) = direction l * squareIter i (direction e)) :
    |f-e| ≤ |l| := by
  induction i generalizing l with
  | zero =>
    by_contra! hh
    apply hh.not_ge
    have hu : direction (f-e) = direction l := by
      rw [angle_ratio,div_eq_iff (norm_ne_zero_iff.mp (by rw [direction_norm]; exact one_ne_zero))]
      simpa only [squareIter,pow_zero,pow_one] using he
    rw [short_equal (q := |f-e|) (by linarith [h.narrow]) hh hu]
  | succ i ih =>
    by_contra! hh
    obtain ⟨s,hs,hu⟩ := h.lifts (i+1)
    obtain ⟨t,ht,hv⟩ := h.swap.lifts (i+1)
    rw [max_comm,min_comm] at ht
    have hd := ih (h.step hs ht hu hv)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
    have hg : |f-e| = max e f - min e f := by
      rcases le_total e f with h|h
      · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    have hl : |t-s| ≤ 1 - |f-e| := by
      rw [hg,abs_le]
      constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
    have hn : direction (t-s) = direction l := by
      rw [hu,hv] at he
      rw [angle_ratio,div_eq_iff (norm_ne_zero_iff.mp (by rw [direction_norm]; exact one_ne_zero))]
      exact he
    rw [short_equal (q := (|f-e| + |l|)/2) (by linarith) (by linarith) hn] at hd
    linarith [abs_nonneg l]

end Chord

private theorem sq_mem {D : Set ℂ} (h : FiniteCuts D) (hu : u ∈ D) (i : ℕ) :
    squareIter i u ∈ D := by
  induction i with
  | zero => simpa [squareIter]
  | succ i ih =>
    rw [square_comp]
    exact h.system.2 (by simpa [squareIter] using ih : squareIter i u ∈ D)

theorem normalize_gap (hw : WakeData α β m w) (hh : β-α < 1/2) :
    ∃ e f, Chord e f ∧ e < f ∧ direction e = direction α ∧ direction f = direction β ∧
      gapArc α β = direction '' Ioo (min e f) (max e f) := by
  obtain ⟨_,_,_,hg,hn⟩ := hw.witness
  obtain ⟨e,he,he'⟩ := normalized_direction (direction_norm α)
  obtain ⟨d,rfl⟩ := equal_phase_period he'
  let f := β + (d:ℝ)
  have he0 : 0 < α + (d:ℝ) := he.1.lt_of_ne (by
    intro ht
    apply zero_off_arc hw (left_mem_Icc.mpr hg.lower.le)
    rw [← he',← ht]; simp [direction])
  have hef : α+(d:ℝ) < f := add_lt_add_left hg.lower _
  have hf : f < 1 := by
    by_contra! h
    apply zero_off_arc hw (t := 1+((-d:ℤ):ℝ))
    · push_cast
      unfold f at h
      constructor <;> linarith [he.2]
    · rw [direction_periodic,show (1:ℝ) = 0+↑(1:ℤ) by norm_num,direction_periodic]
      simp [direction]
  have hf' : direction f = direction β := direction_periodic _ _
  have hl : gapArc α β = direction '' Ioo (min (α+d) f) (max (α+d) f) := by
    rw [min_eq_left hef.le,max_eq_right hef.le]
    ext u
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      exact ⟨t+d,⟨by linarith,by unfold f; linarith⟩,direction_periodic _ _⟩
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
      refine ⟨t+↑(-d),⟨?_,?_⟩,direction_periodic _ _⟩
      · push_cast; linarith
      · unfold f at ht'; push_cast; linarith
  refine ⟨_,_,⟨⟨he0,he.2⟩,⟨he0.trans hef,hf⟩,hef.ne,?_,?_,?_⟩,hef,he',hf',hl⟩
  · rw [abs_of_pos (sub_pos.mpr hef)]
    unfold f; linarith
  · intro l ht
    have hu := hl.symm.subset (mem_image_of_mem direction ht)
    rw [he',hf']
    exact (gap_itinerary_iff hg hn (direction_norm _) (gap_excludes hg hu).2).mpr hu
  · intro i l ht
    have hu := hl.symm.subset (mem_image_of_mem direction ht)
    obtain ⟨hx,hy⟩ := ItineraryCriterion.pair_members (direction α) (direction β) (Nat.succ_pos m)
    have hc := (cut_directions hw).1
    rw [he',hf']
    exact ⟨fun h => (gap_excludes hg hu).2 (h.symm ▸ sq_mem hc hx i),
      fun h => (gap_excludes hg hu).2 (h.symm ▸ sq_mem hc hy i)⟩

theorem companion_ordered (he : e ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hu : squareIter n (direction e) = direction e) :
    ∃ f, Chord e f ∧ squareIter n (direction f) = direction f ∧
      ∃ (Q : Root) (g : Q ≠ cusp), (e < f → direction e = direction (frame g).a ∧
        direction f = direction (frame g).b) ∧ gapArc (frame g).a (frame g).b =
        direction '' Ioo (min e f) (max e f) := by
  have hp : periodicDirection n (direction e) := ⟨direction_norm _,hu⟩
  obtain ⟨r,hl,_⟩ := periodic_parameter_landing hn hp
  obtain ⟨k,hk,D,hD,_⟩ := (PeriodicParameterLanding.landing_parabolic hn hp hl).2.2
  let Q : Root := ⟨r,k,hD.2.2⟩
  have hr : direction e ∈ parameterAccess Q.point := ⟨hl,n,hn,hp⟩
  have h : Q ≠ cusp := by
    intro heq
    rw [heq,show cusp.point = 1/4 from rfl,cusp_access] at hr
    exact arc_end_distinct he.1 (by linarith [he.2]) (by simpa [direction] using
      (mem_singleton_iff.mp hr).symm)
  let F := frame h
  obtain ⟨s,t,hs,hst,h₁,h₂,ha⟩ := normalize_gap F.wake F.narrow
  have hg := (root_portrait F.wake).2.choose_spec
  have hd : F.m+1 ∣ n := F.length.symm ▸ (show Q.time ∣ n from hk)
  rw [root_access F.wake,← h₁,← h₂,mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with hr|hr
  · obtain rfl := unit_lift_unique (Ioo_subset_Ico_self he) (Ioo_subset_Ico_self hs.left) hr
    exact ⟨t,hs,by rw [h₂]; exact (periodic_multiple (period_of_return hg.rightReturn) hd).2,Q,h,fun _ => ⟨h₁,h₂⟩,ha⟩
  · obtain rfl := unit_lift_unique (Ioo_subset_Ico_self he) (Ioo_subset_Ico_self hs.right) hr
    exact ⟨s,hs.swap,by rw [h₁]; exact (periodic_multiple (period_of_return hg.leftReturn) hd).2,
      Q,h,fun ht => (hst.not_ge ht.le).elim,by rw [min_comm,max_comm]; exact ha⟩

theorem companion_chord (he : e ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hu : squareIter n (direction e) = direction e) :
    ∃ f, Chord e f ∧ squareIter n (direction f) = direction f ∧
      ∃ (Q : Root) (g : Q ≠ cusp), gapArc (frame g).a (frame g).b =
        direction '' Ioo (min e f) (max e f) := by
  obtain ⟨f,h,hv,Q,g,_,hr⟩ := companion_ordered he hn hu
  exact ⟨f,h,hv,Q,g,hr⟩

end LeanLibrary.Schleicher
