module

public import LeanLibrary.ComplexDynamics.Tuning.ReturnTimes

/-! Actual parabolic parameters under marked tuning. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.ClosedWake
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParameterRays LeanLibrary.RayExceptions LeanLibrary.WakeBoundary
open LeanLibrary.PeriodicParameterLanding LeanLibrary.FiniteRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ReturnLocus LeanLibrary.OrientedSectors LeanLibrary.PeriodicSpacing
open LeanLibrary.UnitFractionOrbit LeanLibrary.CharacteristicPair

open LeanLibrary.FiniteExceptions LeanLibrary.CenterRootBijection LeanLibrary.ParabolicAccessPeriod
open LeanLibrary.ParameterFibers LeanLibrary.SatelliteWakeMark

variable {a b d e s t : ℝ} {w r c u v : ℂ} {m n i j N : ℕ}

/-- Every parabolic point in a return locus has parabolic straightening.
Count all formal periods dividing the prescribed return to include
satellites and the central cusp, without assuming global bijectivity. -/
theorem parabolic_descent (h : WakeData a b m w) (hc : c ∈ returnLocus a b m w)
    (hp : Parabolic ((m+1)*N) c) : ∃ z, Parabolic N z ∧ StraightensTo a b m w c z := by
  have hn : 0 < N := Nat.pos_of_ne_zero (fun he => by
    have := parabolic_positive hp
    simp [he] at this)
  obtain ⟨J,hJ⟩ := seed_exists h
  have hh (z : ℂ) (hz : z ∈ exceptionSet N) :
      ∃ y ∈ returnLocus a b m w ∩ exceptionSet ((m+1)*N), StraightensTo a b m w y z := by
    obtain ⟨p,K,hk,hr⟩ := hz
    obtain ⟨y,hy,_⟩ := parabolic_tuning h hr.2.2
    obtain ⟨L,hl,_⟩ := hJ.parabolic_lift hr.2.2 hy
    exact ⟨y,⟨hy.source h,_,L,Nat.mul_dvd_mul_left _ hk,hl⟩,hy⟩
  choose f hf hg using hh
  have hi (x y : ℂ) (hx : x ∈ exceptionSet N) (hy : y ∈ exceptionSet N)
      (he : f x hx = f y hy) : x = y := by
    have ht := hg x hx
    rw [he] at ht
    exact ht.unique h (hg y hy)
  have he := (parabolic_count h hn).trans (milnor_count hn).2.symm
  obtain ⟨K,hK,_⟩ := unique_root_component hp
  obtain ⟨z,hz,hf'⟩ := Set.surj_on_of_inj_on_of_ncard_le f hf hi he.le
    ((finite_exceptions (parabolic_positive hp)).subset inter_subset_right)
    c ⟨hc,_,K,dvd_rfl,hK⟩
  have hs := hg z hz
  rw [← hf'] at hs
  obtain ⟨p,L,_,hl⟩ := hz
  obtain ⟨_,hr,_⟩ := hJ.parabolic_lift hl.2.2 hs
  have hpn := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (order_unique hr.2.2 hp)
  exact ⟨z,hpn ▸ hl.2.2,hs⟩

/-- Two prefixes with the same marked parabolic continuation are comparable.
The witnesses are physical parameters and the conclusions concern their
actual return loci. -/
theorem comparable_roots (h : WakeData a b m w) (g : WakeData d e n r)
    (hh : b-a < 1/2) (hg : e-d < 1/2) (hp : Parabolic N c)
    (ha : c ∈ returnLocus a b m w) (hb : c ∈ returnLocus d e n r) :
    (m+1 ∣ n+1 ∧ r ∈ returnLocus a b m w) ∨ (n+1 ∣ m+1 ∧ w ∈ returnLocus d e n r) := by
  obtain ⟨u,hu,hl⟩ := formal_parameter_ray hp
  have hx : u ∈ parameterAccess c := ⟨hl,_,parabolic_positive hp,hu.1⟩
  have hu' := parabolic_cantor h ha hx
  have hv' := parabolic_cantor g hb hx
  have root_dvd {p q : ℕ} {a b : ℝ} {w c u : ℂ} (h : WakeData a b p w)
      (ha : c ∈ returnLocus a b p w) (he : c ≠ w)
      (hu : exactDirection (q+1) u) (hx : u ∈ parameterAccess c) : p+1 ∣ q+1 := by
    apply return_divides h (parabolic_cantor h ha hx)
    rw [hu.1.2]
    have hs := (return_angle_iff h (Nat.succ_pos q)
      (periodic_multiple hu.1 (dvd_mul_left _ _)) hx.1).mpr ha
    have hi : u ∉ ({direction a,direction b} : Set ℂ) := by
      rw [← root_access h]
      exact fun he' => he (parameter_landing_unique hx.1 he'.1)
    exact open_subset_gap h (by simpa [squareIter] using interior_orbit h (Nat.succ_pos q) hs hi 0)
  by_cases he : w = r
  · subst r
    exact Or.inl ⟨dvd_of_eq (order_unique (root_portrait h).1 (root_portrait g).1),
      (return_locus_compact h).2.2⟩
  by_cases hs : c = r
  · subst c
    rw [order_unique hp (root_portrait g).1] at hu
    exact Or.inl ⟨root_dvd h ha (Ne.symm he) hu hx,ha⟩
  by_cases ht : c = w
  · subst c
    rw [order_unique hp (root_portrait h).1] at hu
    exact Or.inr ⟨root_dvd g hb he hu hx,hb⟩
  by_cases hr : r ∈ openWake a b w
  · have hd := nested_division h g hr hs ha hb hx
    exact Or.inl ⟨hd,prefix_root h g hh hg hu' hv' hd⟩
  have hw : w ∈ openWake d e r := by
    by_contra hn
    exact disjoint_left.mp (wakes_separate h g he hr hn)
      ((return_locus_compact h).2.1 ha).2 ((return_locus_compact g).2.1 hb).2
  have hd := nested_division g h hw ht hb ha hx
  exact Or.inr ⟨hd,prefix_root g h hg hh hv' hu' hd⟩

/-- Index the hyperbolic components by their roots, with formal period.
The root of a satellite still carries the period of the child. -/
@[ext] structure Root where
  point : ℂ
  time : ℕ
  parabolic : Parabolic time point

namespace Root

variable {P Q X Y : Root}

theorem point_injective : Injective Root.point := by
  rintro ⟨x,n,hx⟩ ⟨y,k,hy⟩ (he : x = y)
  subst y
  obtain rfl := order_unique hx hy
  rfl

def cusp : Root := ⟨1/4,1,cusp_formal⟩

theorem positive (P : Root) : 0 < P.time := parabolic_positive P.parabolic

theorem nontrivial : 1 < P.time ↔ P ≠ cusp := by
  constructor
  · intro hn he
    rw [he] at hn
    exact (lt_irrefl 1 hn)
  · intro he
    have := P.positive
    by_contra! hle
    apply he
    apply point_injective
    have hp := P.parabolic
    rw [show P.time = 1 by omega] at hp
    exact one_cusp hp

/-- A representative of the short characteristic arc. -/
structure Frame (P : Root) where
  a : ℝ
  b : ℝ
  m : ℕ
  length : m+1 = P.time
  narrow : b-a < 1/2
  wake : WakeData a b m P.point

theorem has_frame (h : P ≠ cusp) : Nonempty (Frame P) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero P.positive.ne'
  have ht := nontrivial.mpr h
  have hp := P.parabolic
  rw [hm] at ht hp
  obtain ⟨_,a,b,_,hs,_,hw,_⟩ := characteristic_pair hp ht
  exact ⟨⟨a,b,m,hm.symm,hs,hw⟩⟩

def frame (h : P ≠ cusp) : Frame P := Classical.choice (has_frame h)

def Frame.graph (F : Frame P) (x y : ℂ) : Prop :=
  StraightensTo F.a F.b F.m P.point x y

theorem Frame.lift (F : Frame P) (Q : Root) :
    ∃! X : Root, F.graph X.point Q.point := by
  obtain ⟨c,hc,hu⟩ := parabolic_tuning F.wake Q.parabolic
  obtain ⟨_,hJ⟩ := seed_exists F.wake
  obtain ⟨_,hr,_⟩ := hJ.parabolic_lift Q.parabolic hc
  exact ⟨⟨_,_,hr.2.2⟩,hc,fun X hx => point_injective (hu _ hx)⟩

/-- Actual tuning via the unique hybrid lift, extended at the cusp. -/
def tune (P Q : Root) : Root := by
  classical
  exact if h : P = cusp then Q else ((frame h).lift Q).choose

theorem tune_spec (h : P ≠ cusp) (Q : Root) :
    (frame h).graph (P.tune Q).point Q.point := by
  unfold tune
  rw [dite_eq_right h]
  exact ((frame h).lift Q).choose_spec.1

theorem tune_eq (h : P ≠ cusp) (he : (frame h).graph X.point Q.point) :
    P.tune Q = X := ((frame h).lift Q).unique (tune_spec h Q) he

@[simp] theorem cusp_tune (Q : Root) : cusp.tune Q = Q := by simp [tune]

@[simp] theorem tune_cusp (P : Root) : P.tune cusp = P := by
  by_cases h : P = cusp
  · simp [h]
  exact tune_eq h (Or.inl ⟨rfl,rfl⟩)

theorem left_cancel (P : Root) : Injective P.tune := by
  intro X Y he
  by_cases h : P = cusp
  · simpa [h] using he
  have hg := tune_spec h X
  rw [he] at hg
  exact point_injective (StraightensTo.unique hg (frame h).wake (tune_spec h Y))

@[simp] theorem tune_time (P Q : Root) : (P.tune Q).time = P.time * Q.time := by
  by_cases h : P = cusp
  · rw [h,cusp_tune,show cusp.time = 1 from rfl,one_mul]
  obtain ⟨_,hJ⟩ := seed_exists (frame h).wake
  obtain ⟨_,hr,_⟩ := hJ.parabolic_lift Q.parabolic (tune_spec h Q)
  rw [← (frame h).length]
  exact order_unique (P.tune Q).parabolic hr.2.2

theorem prefix_iff (h : P ≠ cusp) :
    (∃ Q, P.tune Q = X) ↔ X.point ∈ returnLocus (frame h).a (frame h).b (frame h).m P.point := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact StraightensTo.source (tune_spec h Q) (frame h).wake
  intro hx
  by_cases he : X = P
  · exact ⟨cusp,(tune_cusp P).trans he.symm⟩
  have hp := X.parabolic
  obtain ⟨u,hu,hl⟩ := formal_parameter_ray hp
  have ha : u ∈ parameterAccess X.point := ⟨hl,_,X.positive,hu.1⟩
  have hh : u ∉ ({direction (frame h).a,direction (frame h).b} : Set ℂ) := by
    rw [← root_access (frame h).wake]
    exact fun hv => he (point_injective (parameter_landing_unique hl hv.1))
  have ho : periodicDirection (((frame h).m+1)*X.time) u :=
    periodic_multiple hu.1 (dvd_mul_left _ _)
  have hw := (return_angle_iff (frame h).wake X.positive ho hl).mpr hx
  have hd : (frame h).m+1 ∣ X.time := by
    apply return_divides (frame h).wake hw.2
    rw [hu.1.2]
    exact open_subset_gap (frame h).wake (by
      simpa [squareIter] using interior_orbit (frame h).wake X.positive hw hh 0)
  obtain ⟨k,hk⟩ := hd
  rw [hk] at hp
  obtain ⟨z,hz,hg⟩ := parabolic_descent (frame h).wake hx hp
  exact ⟨⟨z,k,hz⟩,tune_eq h hg⟩

/-- Comparability for the real tuning operation, including the case
where the common result is one of the proposed factors. -/
theorem prefix_comparable (he : P.tune X = Q.tune Y) :
    (∃ R, P.tune R = Q) ∨ ∃ R, Q.tune R = P := by
  by_cases h : P = cusp
  · exact Or.inl ⟨Q,by simp [h]⟩
  by_cases g : Q = cusp
  · exact Or.inr ⟨P,by simp [g]⟩
  rw [prefix_iff h,prefix_iff g]
  exact (comparable_roots (frame h).wake (frame g).wake (frame h).narrow (frame g).narrow
    (P.tune X).parabolic ((prefix_iff h).mp ⟨X,rfl⟩) ((prefix_iff g).mp ⟨Y,he.symm⟩)).imp
      And.right And.right

end Root

end LeanLibrary.Tuning
