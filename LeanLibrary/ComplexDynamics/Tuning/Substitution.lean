module

public import LeanLibrary.ComplexDynamics.Tuning.ProjectedGap

/-! Binary substitution for characteristic rays of arbitrary tuned components. -/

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

open LeanLibrary.WindowFrontier LeanLibrary.CanonicalRays LeanLibrary.SectorCuts LeanLibrary.MinimumArc
open LeanLibrary.OrbitTurnSum LeanLibrary.TrappedReturn LeanLibrary.ParabolicWake
open LeanLibrary.RationalLanding LeanLibrary.FiniteClusterLimit LeanLibrary.RayPersistence
open LeanLibrary.MilnorGeometry LeanLibrary.ClosedRay LeanLibrary.QuadraticRigidity

variable {a b d e s t : ℝ} {w r c u v : ℂ} {m n i j N : ℕ}

variable {x y z : ℂ} {k : ℕ} {A : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {U : Set ℂ}


theorem zero_off_arc (g : WakeData d e n r) (ht : t ∈ Icc d e) :
    direction t ≠ 1 := by
  have hc : (1:ℂ) ∈ parameterAccess (1/4) := by rw [cusp_access]; exact rfl
  have hn := return_not_cusp g (return_locus_compact g).2.2
  intro he
  rcases ht.1.eq_or_lt with h|h
  · rw [← h] at he
    exact hn (parameter_landing_unique g.left (he.symm ▸ hc.1))
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h'] at he
    exact hn (parameter_landing_unique g.right (he.symm ▸ hc.1))
  have hw := gap_lands_in_wake g (parabolic_in_set cusp_formal) hc.1 ⟨t,⟨h,h'⟩,he⟩
  rw [wake_formula g] at hw
  exact beyond_cardioid g ((hw.resolve_left (Ne.symm hn)).2) rfl

/-- A real lift of the inverse branch stays in a single open half-turn
at every step before return. No choice of expansion at dyadics is needed. -/
theorem constant_bit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc d e))
    (hf' : ∀ t ∈ Icc d e, direction (2*f t) ≠ 1) (hs : s ∈ Icc d e) (ht : t ∈ Icc d e) :
    circleBit (direction (f s)) = circleBit (direction (f t)) := by
  obtain ⟨x,hx,hx'⟩ := normalized_direction (direction_norm (f s))
  obtain ⟨l,hl⟩ := equal_phase_period hx'
  let F (z : ℝ) := f z + (l:ℝ)
  have hc : ContinuousOn F (Icc d e) := hf.add continuousOn_const
  have h0 {u : ℝ} (hu : u ∈ F '' Icc d e) : direction (2*u) ≠ 1 := by
    obtain ⟨z,hz,rfl⟩ := hu
    unfold F
    rw [show 2*(f z + (l:ℝ)) = 2*f z + ↑(2*l) by push_cast; ring,direction_periodic]
    exact hf' _ hz
  have hz : (0:ℝ) ∉ F '' Icc d e := fun hu => h0 hu (by simp [direction])
  have hh : (1/2:ℝ) ∉ F '' Icc d e := fun hu => h0 hu (by
    rw [show (2:ℝ)*(1/2) = 0+↑(1:ℤ) by norm_num,direction_periodic]; simp [direction])
  have ho : (1:ℝ) ∉ F '' Icc d e := fun hu => h0 hu (by
    rw [show (2:ℝ)*1 = 0+↑(2:ℤ) by norm_num,direction_periodic]; simp [direction])
  have hm := (isPreconnected_Icc.image F hc).ordConnected
  have mx : x ∈ F '' Icc d e := ⟨s,hs,hl.symm⟩
  have my : F t ∈ F '' Icc d e := mem_image_of_mem _ ht
  have hy : F t ∈ Ico (0:ℝ) 1 :=
    ⟨le_of_not_gt (fun h => hz (hm.out my mx ⟨h.le,hx.1⟩)),
      lt_of_not_ge (fun h => ho (hm.out mx my ⟨hx.2.le,h⟩))⟩
  have ht' : direction (F t) = direction (f t) := direction_periodic _ _
  rw [← hx',← ht',bit_value hx,bit_value hy,decide_eq_decide]
  exact ⟨fun h => le_of_not_gt (fun he => hh (hm.out my mx ⟨he.le,h⟩)),
    fun h => le_of_not_gt (fun he => hh (hm.out mx my ⟨he.le,h⟩))⟩

/-- The j-th bit of the branch is the j-th bit of its fixed endpoint. -/
theorem branch_bit (g : WakeData d e n r) {q : Bool} (hu : u ∈ digitArc d e n q)
    (hi : i < n+1) :
    circleBit (squareIter i u) = circleBit (squareIter i (direction (edge d e q))) := by
  let f (z : ℝ) := angleAfter i (pullAngle d e n q z)
  have hf : Continuous f := by unfold f angleAfter pullAngle; dsimp; fun_prop
  have he (z : ℝ) (hz : z ∈ Icc d e) : direction (2*f z) ≠ 1 := by
    unfold f
    rw [← angle_next,angle_power]
    intro h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
    have hh := pull_direction g q z
    apply zero_off_arc g hz
    rw [← hh,hk,square_comp,h]
    simp [squareIter]
  obtain ⟨_,⟨s,hs,rfl⟩,rfl⟩ := hu
  have ht : edge d e q ∈ Icc d e := by
    cases q <;> simp [edge,(root_portrait g).2.choose_spec.lower.le]
  have hw := constant_bit hf.continuousOn he hs ht
  have hq : pullAngle d e n q (edge d e q) = edge d e q := by simp [pullAngle,edge]
  unfold f at hw
  rwa [hq,angle_power,angle_power] at hw

namespace Root

variable {P Q X : Root}

theorem nonunit_tune (h : P ≠ cusp) (Q : Root) : P.tune Q ≠ cusp :=
  nontrivial.mp (by
    rw [tune_time]
    exact (nontrivial.mpr h).trans_le (Nat.le_mul_of_pos_right _ Q.positive))

theorem tune_ne_left (P : Root) (h : Q ≠ cusp) : P.tune Q ≠ P :=
  fun he => h (P.left_cancel (he.trans (tune_cusp P).symm))

def ray (h : P ≠ cusp) (j : Bool) : ℂ :=
  direction (edge (frame h).a (frame h).b j)

def bit (h : P ≠ cusp) (j : Bool) (i : ℕ) :=
  circleBit (squareIter i (ray h j))

theorem ray_mem (h : P ≠ cusp) (j : Bool) : ray h j ∈ parameterAccess P.point := by
  rw [root_access (frame h).wake]
  cases j <;> simp [ray,edge]

theorem ray_angular (h : P ≠ cusp) (Q : Root) (j : Bool) :
    ray (nonunit_tune h Q) j ∈ angularCantor (frame h).a (frame h).b (frame h).m :=
  parabolic_cantor (frame h).wake (StraightensTo.source (tune_spec h Q) (frame h).wake)
    (ray_mem _ _)

/-- The correspondence with the physical parameter plane. This uses
the actual hybrid map on the parabolic lift and the projected gap. -/
theorem ray_digits (h : P ≠ cusp) (g : Q ≠ cusp) (j : Bool) (i : ℕ) :
    readDigit (frame h).a (frame h).b (frame h).m
      (squareIter (P.time*i) (ray (nonunit_tune h Q) j)) = bit g j i := by
  let F := frame h
  let G := frame g
  let K := frame (nonunit_tune h Q)
  have he := tune_spec h Q
  have hn : (P.tune Q).point ≠ P.point := fun e => tune_ne_left P g (point_injective e)
  have hp : K.m+1 = (F.m+1)*(G.m+1) := by
    rw [K.length,F.length,G.length,tune_time]
  have hc : Parabolic (G.m+1) Q.point := G.length.symm ▸ Q.parabolic
  have hl := StraightensTo.source he F.wake
  obtain ⟨y,U,D,V,H,A,M,hH,f⟩ := StraightensTo.parabolic_access_map F.wake he hn hc
  obtain ⟨s,t,hw,hs,ht⟩ := f.projected_pair F.wake hH M K.wake F.narrow K.narrow hn hl hp hc
  obtain ⟨hs',ht'⟩ := ordered_pair_unique hw G.wake
  let u := ray (nonunit_tune h Q) j
  have hu : u ∈ angularCantor F.a F.b F.m := ray_angular h Q j
  have hx : A u = ray g j := by
    cases j
    · exact hs.symm.trans hs'
    · exact ht.symm.trans ht'
  have hv : u ∈ ({direction K.a,direction K.b} : Set ℂ) := by
    rw [← root_access K.wake]; exact ray_mem _ _
  have ha := f.avoids_edges F.wake hH K.wake hn hp hu hv
  change readDigit F.a F.b F.m (squareIter (P.time*i) u) = circleBit (squareIter i (ray g j))
  rw [← F.length,← hx,← f.iterate hu]
  symm
  apply f.bit F.wake hH (cantor_forward hu _)
  rw [f.iterate hu]
  have ht := ha (i+1)
  rw [square_comp] at ht
  simpa only [squareIter,pow_one] using ht

theorem bit_substitution (h : P ≠ cusp) (g : Q ≠ cusp) (j : Bool) (k i : ℕ) (hi : i < P.time) :
    bit (nonunit_tune h Q) j (P.time*k+i) = bit h (bit g j k) i := by
  simp only [bit, square_comp (P.time*k) i]
  rw [show circleBit (squareIter k (ray g j)) = _ from (ray_digits h g j k).symm]
  let F := frame h
  have hu := ray_angular h Q j k
  rw [F.length] at hu
  have hi' : i < F.m+1 := by rwa [F.length]
  rcases hu with hu|hu <;> rw [read_digit F.wake hu] <;> exact branch_bit F.wake hu hi'

end Root

end LeanLibrary.Tuning
