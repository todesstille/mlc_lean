module

public import LeanLibrary.ComplexDynamics.Schleicher.ImpressionSide

/-! A parameter impression through a deep point sees only the two
outer angular windows at every marked return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Metric Filter Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ReturnLocus LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.GapComponent LeanLibrary.GapParameters LeanLibrary.TwoWakeSides
open LeanLibrary.FiniteRayCuts LeanLibrary.ParameterRayCuts LeanLibrary.PairComplement
open LeanLibrary.WindowFrontier LeanLibrary.SatelliteNesting LeanLibrary.SectorCoordinates
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.CriticalCoordinate
variable {x y z u v r w : ℂ} {B U M : Set ℂ} {P Q : Root}
  {α β s t : ℝ} {m n i j : ℕ}

open LeanLibrary.InnerDirections LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair
open LeanLibrary.RayExceptions LeanLibrary.RationalLanding LeanLibrary.RayPersistence
open LeanLibrary.Tuning.CriticalRay LeanLibrary.MilnorGeometry

theorem fiber_symm (hx : x ∈ mandelbrotSet) (hy : y ∈ fiber x) : x ∈ fiber y := by
  refine ⟨hx,fun h => ?_⟩
  obtain ⟨B,hB,hy',hx',hh⟩ := h
  exact hy.2 ⟨B,hB,hx',hy',fun hz => hh
    (by rw [← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hx')⟩

theorem deep_impression (hx : DeepReturns x) (hu : ‖u‖ = 1) (hi : x ∈ impression u) :
    impression u ⊆ fiber x := by
  obtain ⟨z,hz₀,hz⟩ := one_fiber hu
  have he := (same_deep_fiber hx (fiber_symm (impression_member hu hz₀) (hz hi))).2
  exact hz.trans he.subset

theorem deep_irrational (hx : DeepReturns x) (hu : ‖u‖ = 1) (hi : x ∈ impression u)
    (q : ℚ) : u ≠ direction (q:ℝ) := by
  rintro rfl
  obtain ⟨i,n,hn,he⟩ := direction_repeats
    (rational_order q (rational_multiple q) (direction_integer q.num))
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  obtain ⟨d,hd,_⟩ := rational_parameter_landing hu (show 0 < p by omega) he.symm
  have hh := deep_impression hx hu hi (landing_in_impression hu hd)
  exact deep_no_landing (same_deep_fiber hx hh).1 q hd

theorem deep_off_endpoint (hx : DeepReturns x) (hu : ‖u‖ = 1) (hi : x ∈ impression u)
    (hv : v ∈ parameterAccess w) : u ≠ v := by
  obtain ⟨q,rfl⟩ := periodic_rational hv
  exact deep_irrational hx hu hi q

private theorem left_inner_data (hw : WakeData α β m w) :
    direction (leftInner α β m) ∈ angularCantor α β m ∧
    (∃ q : ℚ, direction (leftInner α β m) = direction (q:ℝ)) ∧
    ∀ j : ℕ, 0 < j → squareIter j (direction (leftInner α β m)) ≠ direction (leftInner α β m) := by
  let t := leftInner α β m
  have hg := (root_portrait hw).2.choose_spec
  have ht := (inner_return hg).1
  change direction (angleAfter (m+1) t) = direction β at ht
  have hd := digit_bounds hw
  change α < t ∧ t < rightInner α β m ∧ rightInner α β m < β at hd
  have hb : direction β ∈ angularCantor α β m := endpoint_cantor hw (Or.inr rfl)
  have he := ht
  rw [angle_power] at he
  refine ⟨?_,?_,?_⟩
  · intro j
    cases j with
    | zero =>
      rw [Nat.mul_zero,show squareIter 0 = id from funext fun _ => by simp [squareIter]]
      left
      rw [left_digit]
      exact ⟨t,⟨hd.1.le,le_rfl⟩,rfl⟩
    | succ i =>
      change squareIter ((m+1)*(i+1)) (direction t) ∈ _
      rw [Nat.mul_succ,Nat.add_comm,square_comp,he]
      exact hb i
  · obtain ⟨q,hq⟩ := periodic_rational (u := direction β)
      (by rw [root_access hw]; exact Or.inr rfl : direction β ∈ parameterAccess w)
    obtain ⟨k,hk⟩ := WindowPullback.equal_phase_period (ht.trans hq.symm)
    refine ⟨(q+k)/2^(m+1),congrArg direction ?_⟩
    push_cast
    rw [eq_div_iff (by positivity : (2:ℝ)^(m+1) ≠ 0),mul_comm]
    exact hk
  intro j hj he'
  have hu : periodicDirection j (direction t) := ⟨direction_norm _,he'⟩
  have hf := (ParameterFibers.periodic_multiple hu (dvd_mul_left j (m+1))).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.mul_succ,Nat.add_comm,square_comp,he,
    (ParameterFibers.periodic_multiple (period_of_return hg.rightReturn)
      (dvd_mul_right (m+1) k)).2] at hf
  exact arc_end_distinct (hd.2.1.trans hd.2.2) (by linarith [hg.upper,hd.1]) hf.symm

/-- The gap between the two first windows cannot contain an angle
whose impression meets a deep point of the copy. A whole subarc from
such an angle to the rational inner endpoint would miss every periodic
separator in the copy. -/
theorem deep_window (hw : WakeData α β m w) (hc : x ∈ returnLocus α β m w)
    (hx : DeepReturns x) (hu : ‖u‖ = 1) (hi : x ∈ impression u) :
    u ∈ closedWindows α β m := by
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  have hn : x ≠ w := deep_nonparabolic hx P
  have ha : u ≠ direction α := deep_off_endpoint hx hu hi
    (by rw [root_access hw]; exact Or.inl rfl : direction α ∈ parameterAccess w)
  have hb : u ≠ direction β := deep_off_endpoint hx hu hi
    (by rw [root_access hw]; exact Or.inr rfl : direction β ∈ parameterAccess w)
  have hg := (root_portrait hw).2.choose_spec
  obtain ⟨t,ht,rfl⟩ := (impression_side hw hu hi hn ha hb).mp
    (((return_locus_iff hw).mp hc).resolve_left hn).1
  let l := leftInner α β m
  let r := rightInner α β m
  rw [closedWindows,left_digit,right_digit]
  rcases le_or_gt t l with h|hl
  · exact Or.inl ⟨t,⟨ht.1.le,h⟩,rfl⟩
  rcases le_or_gt r t with h|hr
  · exact Or.inr ⟨t,⟨h,ht.2.le⟩,rfl⟩
  exfalso
  obtain ⟨he,⟨q,hq⟩,hp⟩ := left_inner_data hw
  obtain ⟨z,hz,hi'⟩ := angular_impression hw he
  have hd : α < l ∧ l < r ∧ r < β := digit_bounds hw
  have hC : IsPreconnected (direction '' Icc l t) :=
    isPreconnected_Icc.image _ (show Continuous direction by unfold direction; fun_prop).continuousOn
  have hs : z ∈ periodicFiber x := by
    refine impression_arc hw hc hz hi hi' hC
      (mem_image_of_mem direction (right_mem_Icc.mpr hl.le))
      (mem_image_of_mem direction (left_mem_Icc.mpr hl.le)) ?_ ?_
    · rintro _ ⟨s,_,rfl⟩
      exact direction_norm _
    rintro _ ⟨s,⟨hs,hs'⟩,rfl⟩ hmem
    have hh : direction s ∈ closedWindows α β m := by simpa [squareIter] using hmem 0
    rw [closedWindows,left_digit,right_digit] at hh
    have hin : s ∈ Icc α β := ⟨hd.1.le.trans hs,hs'.trans ht.2.le⟩
    rcases hh with ⟨a,⟨ha,hb⟩,he⟩|⟨a,⟨ha,hb⟩,he⟩
    · have hsa : a = s := gap_injective hg.upper ⟨ha,hb.trans (hd.2.1.trans hd.2.2).le⟩ hin he
      have hsl : s = l := hs.antisymm' (hsa ▸ hb)
      rw [hsl]
      exact hp
    · have hsa : a = s := gap_injective hg.upper ⟨(hd.1.trans hd.2.1).le.trans ha,hb⟩ hin he
      exact (hr.not_ge (ha.trans (hsa.symm ▸ hs'))).elim
  have hh := (same_deep_fiber hx ((deep_fibers hx).1.symm.subset hs)).1
  exact deep_irrational hh (direction_norm _) hi' q hq

end LeanLibrary.Schleicher
