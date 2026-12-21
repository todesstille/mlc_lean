module

public import LeanLibrary.ComplexDynamics.Tuning.InfiniteDigits

/-! Every nondyadic target has one marked access. Every dyadic target has two. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
open LeanLibrary.EdgeFibers LeanLibrary.FourRayTips LeanLibrary.FourRayReturn
open LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnLocus
open LeanLibrary.RoomSeparation LeanLibrary.NeutralChords
open LeanLibrary.RayOrder LeanLibrary.RayReciprocity LeanLibrary.SectorCoordinates
open LeanLibrary.MinimumArc LeanLibrary.DistinctLandingDensity
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.CharacteristicPair
open LeanLibrary.ParabolicWake LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

namespace AccessMap

variable (h : AccessMap α β m c d H A)
  (hw : WakeData α β m w)
  (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)

include h hw hh in
theorem nondyadic (hv : ‖v‖ = 1) (hn : avoidsAnchor v) :
    ∃! u, u ∈ angularCantor α β m ∧ A u = v := by
  obtain ⟨u,⟨hu,he⟩,_⟩ := infinite_word hw (fun i => circleBit (squareIter i v))
  have ha : avoidsAnchor (A u) := by
    intro i hi
    rw [← h.iterate hu] at hi
    have hf := endpoint_fixed hw ((h.anchor_iff hw hh (cantor_forward hu _)).mp hi)
    have hs (j : ℕ) : circleBit (squareIter j (squareIter i v)) =
        readDigit α β m (squareIter ((m+1)*i) u) := by
      rw [← square_comp,← he,Nat.mul_add,square_comp,← iter_squareIter (m+1) j]
      exact congrArg _ (hf.iterate j).eq
    have hv' := power_direction_norm hv i
    have hx : squareIter i v = squareIter 1 (squareIter i v) := by
      refine bit_injective hv' (power_direction_norm hv' 1) ?_
      intro j
      rw [← square_comp 1 j,hs j,hs (1+j)]
    have hy : squareIter i v = (squareIter i v)^2 := by simpa [squareIter] using hx
    apply hn i
    exact mul_left_cancel₀ (norm_ne_zero_iff.mp (hv'.trans_ne one_ne_zero))
      (by rw [mul_one,← sq,← hy])
  have heq : A u = v := by
    refine bit_injective (h.unit hu) hv ?_
    intro i
    rw [← h.iterate hu,h.bit hw hh (cantor_forward hu _) ?_,he]
    rw [h.iterate hu]
    exact fun hx => ha (i+1) (by rw [square_comp]; simpa [squareIter] using hx)
  refine ⟨u,⟨hu,heq⟩,?_⟩
  rintro a ⟨ha',he'⟩
  exact (h.decode hw hh h hh hu ha' (heq.trans he'.symm) ha).symm

include h hw hh in
theorem dyadic (hv : squareIter k v = 1) :
    ∃ a b : ℂ, a ≠ b ∧ {u ∈ angularCantor α β m | A u = v} = {a,b} := by
  have ha : direction α ∈ ({direction α,direction β} : Set ℂ) := by simp
  have hb : direction β ∈ ({direction α,direction β} : Set ℂ) := by simp
  obtain ⟨a,ha1,ha2,ha3⟩ := h.branch_lift hw (endpoint_cantor hw ha)
    (hv.trans (h.endpoint hw ha).symm)
  obtain ⟨b,hb1,hb2,hb3⟩ := h.branch_lift hw (endpoint_cantor hw hb)
    (hv.trans (h.endpoint hw hb).symm)
  have hg := (root_portrait hw).2.choose_spec
  refine ⟨a,b,?_,?_⟩
  · intro he
    rw [he,hb2] at ha2
    exact hg.lower.ne (gap_injective hg.upper (left_mem_Icc.mpr hg.lower.le)
      (right_mem_Icc.mpr hg.lower.le) ha2.symm)
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    have hi := (h.anchor_iff hw hh (cantor_forward hz k)).mp
      (by rw [h.iterate hz,hz',hv])
    rcases hi with he|he
    · exact Or.inl (h.branch_inj hw hz ha1 (hz'.trans ha3.symm) (he.trans ha2.symm))
    exact Or.inr (h.branch_inj hw hz hb1 (hz'.trans hb3.symm)
      ((show _ = direction β from he).trans hb2.symm))
  rintro (rfl|he)
  · exact ⟨ha1,ha3⟩
  rw [show z = b from he]; exact ⟨hb1,hb3⟩

end AccessMap

theorem AccessMap.preserves_aperiodicity (h : AccessMap α β m c d H A)
    (hw : WakeData α β m w)
    (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hu : u ∈ angularCantor α β m) (hi : Injective fun i => squareIter i u) :
    Injective fun i => squareIter i (A u) := by
  intro i j he
  have hn : avoidsAnchor (A (squareIter ((m+1)*i) u)) := by
    intro k
    rw [h.iterate hu,← square_comp]
    exact h.aperiodic hw hh hu hi _
  have hx := h.decode hw hh h hh (cantor_forward hu i) (cantor_forward hu j)
    (by rw [h.iterate hu,h.iterate hu]; exact he) hn
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (hi hx)

open Classical in
theorem angular_projection (hw : WakeData α β m w) :
    ∃ A : ℂ → ℂ,
      A '' angularCantor α β m = directionsCircle ∧
      (∀ v ∈ directionsCircle, {u ∈ angularCantor α β m | A u = v}.ncard =
        if avoidsAnchor v then 1 else 2) ∧
      (∀ c d : ℂ, ∀ U D V x y H, Geometry c α β m x y U D V →
        Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H →
        RayModel c (seriesAt c) → RayModel d (seriesAt d) → AccessMap α β m c d H A) := by
  classical
  obtain ⟨c,U,H,A,hh,ht⟩ := reference_access hw
  refine ⟨A,?_,?_,fun _ _ _ _ _ _ _ _ => ht.common hw hh⟩
  · ext v
    rw [circle_properties.2]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ht.unit hu
    intro hv
    by_cases hn : avoidsAnchor v
    · exact (ht.nondyadic hw hh hv hn).exists
    obtain ⟨k,hk⟩ := not_forall.mp hn
    obtain ⟨a,_,_,ha'⟩ := ht.dyadic hw hh (not_not.mp hk)
    exact ⟨a,show a ∈ {u ∈ angularCantor α β m | A u = v} by rw [ha']; simp⟩
  intro v hv
  split
  · exact ncard_eq_one.mpr (by
      obtain ⟨a,ha',hu⟩ := ht.nondyadic hw hh ((circle_properties.2 _).mp hv) (by assumption)
      exact ⟨a,Set.eq_singleton_iff_unique_mem.mpr ⟨ha',fun _ hb => hu _ hb⟩⟩)
  · rename_i hn
    obtain ⟨k,hk⟩ := not_forall.mp hn
    obtain ⟨a,b,hn',he'⟩ := ht.dyadic hw hh (not_not.mp hk)
    rw [he',ncard_pair hn']

end LeanLibrary.Tuning
