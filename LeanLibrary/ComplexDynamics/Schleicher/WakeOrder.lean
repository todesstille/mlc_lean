module

public import LeanLibrary.ComplexDynamics.Schleicher.Global
public import LeanLibrary.ComplexDynamics.Tuning.Result

/-! Transport of the two sides of a periodic ray pair under tuning. -/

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

theorem gap_order (hu : ‖u‖ = 1) (hl : α < β) (hr : β < α+1)
    (ha : u ≠ direction α) (hb : u ≠ direction β) :
    u ∈ gapArc α β ↔ cyclicSum (direction α) u (direction β) = -Real.pi := by
  constructor
  · rintro ⟨t,⟨h₁,h₂⟩,rfl⟩
    exact ordered_sum h₁ h₂ hr
  intro he
  obtain ⟨t,_,rfl⟩ := normalized_direction hu
  obtain ⟨s,⟨hs,hs'⟩,h⟩ := lift_angle t α
  rw [← h] at ha hb he
  have ha' : α < s := hs.lt_of_ne (fun ht => ha (congrArg direction ht.symm))
  rcases lt_or_ge s β with hs | hs
  · exact ⟨_,⟨ha',hs⟩,h⟩
  have hb' : β < s := hs.lt_of_ne (fun ht => hb (congrArg direction ht.symm))
  rw [reversed_sum,ordered_sum hl hb' hs'] at he
  linarith [Real.pi_pos]

theorem landing_side (hw : WakeData α β m w) (hu : ‖u‖ = 1)
    (hl : ParameterLands u x) (hne : x ≠ w) :
    x ∈ openWake α β w ↔ cyclicSum (direction α) u (direction β) = -Real.pi := by
  obtain ⟨c,z,g,hg,hc⟩ := hw.witness
  have ha : u ≠ direction α := by rintro rfl; exact hne (tendsto_nhds_unique hl hw.left)
  have hb : u ≠ direction β := by rintro rfl; exact hne (tendsto_nhds_unique hl hw.right)
  rw [← gap_order hu hg.lower hg.upper ha hb]
  constructor
  · intro hx
    obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
      (hl.eventually ((wake_open hw).mem_nhds hx))).exists
    change parameterRay u t ∈ openWake α β w at ht'
    rw [wake_identification hg hc hw.left hw.right] at ht'
    simpa only [phase_value hu ht] using
      (exterior_window_iff hg hc (parameter_ray_coord hu ht).1).mp ht'
  · intro hi
    have hh := gap_lands_in_wake hw (tip_member hu hl) hl hi
    rw [wake_formula hw] at hh
    exact (hh.resolve_left hne).2

/-- All the products, even at different parameters, use one projection
of the angular Cantor set. -/
theorem project_edges (h : P ≠ cusp) (g : Q ≠ cusp)
    {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}
    (hH : Surgery.Realizes ((quadraticMap c)^[(frame h).m+1])
      (trapped c ((frame h).m+1) U) d H)
    (hA : AccessMap (frame h).a (frame h).b (frame h).m c d H A) (j : Bool) :
    A (ray (nonunit_tune h Q) j) = ray g j := by
  let F := frame h
  let G := frame g
  let K := frame (nonunit_tune h Q)
  have he := tune_spec h Q
  have hn : (P.tune Q).point ≠ P.point := fun e => tune_ne_left P g (point_injective e)
  have hp : K.m+1 = (F.m+1)*(G.m+1) := by
    rw [K.length,F.length,G.length,tune_time]
  have hc : Parabolic (G.m+1) Q.point := G.length.symm ▸ Q.parabolic
  have hl := StraightensTo.source he F.wake
  obtain ⟨_,_,_,_,L,_,M,hL,_⟩ := StraightensTo.parabolic_access_map F.wake he hn hc
  have f := hA.common F.wake hH M hL (parabolic_model (P.tune Q).parabolic) (parabolic_model hc)
  obtain ⟨s,t,hw,hs,ht⟩ := f.projected_pair F.wake hL M K.wake F.narrow K.narrow hn hl hp hc
  obtain ⟨hs',ht'⟩ := ordered_pair_unique hw G.wake
  cases j
  · exact hs.symm.trans hs'
  · exact ht.symm.trans ht'

/-- The wake side of the marked root in the physical plane. -/
def side (g : Q ≠ cusp) := openWake (frame g).a (frame g).b Q.point

private theorem projected_sample (h : P ≠ cusp) (R : Root)
    {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}
    (hH : Surgery.Realizes ((quadraticMap c)^[(frame h).m+1])
      (trapped c ((frame h).m+1) U) d H)
    (hA : AccessMap (frame h).a (frame h).b (frame h).m c d H A) :
    ∃ u ∈ angularCantor (frame h).a (frame h).b (frame h).m,
      (‖u‖ = 1 ∧ ParameterLands u (P.tune R).point) ∧
      (‖A u‖ = 1 ∧ ParameterLands (A u) R.point) := by
  by_cases g : R = cusp
  · subst R
    rw [tune_cusp]
    have he : direction (frame h).a ∈
        ({direction (frame h).a,direction (frame h).b} : Set ℂ) := Or.inl rfl
    refine ⟨_,endpoint_cantor (frame h).wake he,
      ⟨direction_norm _,(frame h).wake.left⟩,?_⟩
    rw [hA.endpoint (frame h).wake he]
    exact ⟨norm_one,(ParameterFibers.mem_grid_fiber (by decide : 0 < 1) |>.mp
      (by change (1:ℂ) ∈ ParameterFibers.gridFiber 1 (1/4); rw [(ParameterFibers.cusp_fiber (by decide : 0 < 1)).2]; simp)).2⟩
  refine ⟨_,ray_angular h R false,⟨direction_norm _,(frame (nonunit_tune h R)).wake.left⟩,?_⟩
  rw [project_edges h g hH hA]
  exact ⟨direction_norm _,(frame g).wake.left⟩

/-- The two landing parameters need not be parabolic or known to
correspond under tuning. Only the two directions are related. -/
theorem projected_side (h : P ≠ cusp) (g : Q ≠ cusp)
    {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}
    (hH : Surgery.Realizes ((quadraticMap c)^[(frame h).m+1])
      (trapped c ((frame h).m+1) U) d H)
    (hA : AccessMap (frame h).a (frame h).b (frame h).m c d H A)
    (hu : u ∈ angularCantor (frame h).a (frame h).b (frame h).m)
    (hl : ParameterLands u x) (hr : ParameterLands (A u) y)
    (hn' : x ≠ (P.tune Q).point) (hn : y ≠ Q.point) :
    x ∈ side (nonunit_tune h Q) ↔ y ∈ side g := by
  have hu' := cantor_unit hu
  have hv := hA.unit hu
  unfold side
  rw [landing_side (frame (nonunit_tune h Q)).wake hu' hl hn',
    landing_side (frame g).wake hv hr hn]
  have ha : ray g false ≠ A u := by
    intro he
    exact hn (tendsto_nhds_unique hr (he ▸ (ray_mem g false).1))
  have hb : A u ≠ ray g true := by
    intro he
    rw [he] at hr
    exact hn (tendsto_nhds_unique hr (frame g).wake.right)
  have hg := (root_portrait (frame g).wake).2.choose_spec
  have hc : ray g true ≠ ray g false := fun e => hg.lower.ne
    (gap_injective hg.upper (left_mem_Icc.mpr hg.lower.le) (right_mem_Icc.mpr hg.lower.le) e.symm)
  have hs := hA.order hH (ray_angular h Q false) hu (ray_angular h Q true)
    (by rw [project_edges h g hH hA]; exact ha)
    (by rw [project_edges h g hH hA]; exact hb)
    (by rw [project_edges h g hH hA,project_edges h g hH hA]; exact hc)
  rw [project_edges h g hH hA,project_edges h g hH hA] at hs
  exact iff_of_eq (congrArg (fun x => x = -Real.pi) hs.symm)

theorem root_side_tune (h : P ≠ cusp) (g : Q ≠ cusp) (hne : R ≠ Q) :
    (P.tune R).point ∈ side (nonunit_tune h Q) ↔ R.point ∈ side g := by
  obtain ⟨c,U,H,A,hH,hA⟩ := reference_access (frame h).wake
  obtain ⟨u,hu,⟨_,hl⟩,⟨_,hr⟩⟩ := projected_sample h R hH hA
  have hn : R.point ≠ Q.point := fun e => hne (point_injective e)
  have hn' : (P.tune R).point ≠ (P.tune Q).point :=
    fun e => hne (P.left_cancel (point_injective e))
  exact projected_side h g hH hA hu hl hr hn' hn

end LeanLibrary.Schleicher
