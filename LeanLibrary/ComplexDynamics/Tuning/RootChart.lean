module

public import LeanLibrary.ComplexDynamics.Tuning.RootMultiplier

/-! The inverse multiplier chart on the repelling side of a root. -/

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

open LeanLibrary.HyperbolicLanding LeanLibrary.BoundaryExtension

open LeanLibrary.PeriodicPointAccess LeanLibrary.AnalyticLanding LeanLibrary.RayPersistence
open LeanLibrary.CardioidPortrait LeanLibrary.DividingFixedPoint LeanLibrary.ParabolicRayPeriod
open LeanLibrary.BlockRotation LeanLibrary.RayReturn LeanLibrary.ReturnMembership
open LeanLibrary.ExternalPotential LeanLibrary.ReturnFilledSet LeanLibrary.ClosedReturnMap
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimaryRayPeriod

open LeanLibrary.ComponentIntersections

/-- The nonvertex fixed point condition on the *source*. There is no
connectivity requirement on the small filled set and no target bound. -/
def OtherFixed (α β : ℝ) (m : ℕ) (c z : ℂ) : Prop :=
  ∃ x y U D V, Geometry c α β m x y U D V ∧ z ∈ trapped c (m+1) U ∧ z ≠ x ∧
    (quadraticMap c)^[m+1] z = z

theorem OtherFixed.period (h : OtherFixed α β m c z) :
    minimalPeriod (quadraticMap c) z = m+1 := by
  obtain ⟨x,_,_,_,_,M,hi,hx,hf⟩ := h
  rw [← M.thick.exactSet] at hi
  exact Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd hf)
    (phase_divides M.filled_set.2.2.1 hi hx iterate_minimalPeriod)

theorem root_specialization (hw : WakeData α β m w) {P : ℂ → ℂ → Prop}
    (hp : ∀ z, UnitTime w z (m+1) → ∀ᶠ p : ℂ × ℂ in 𝓝 (w,z),
      OtherFixed α β m p.1 p.2 → P p.1 p.2) :
    ∀ᶠ c in 𝓝 w, ∀ z, OtherFixed α β m c z → P c z := by
  by_contra hn
  obtain ⟨C,hC,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [not_forall] at h
  choose Z hi he using h
  have hb (i : ℕ) : Z i ∈ closedBall (0 : ℂ) 2 := by
    obtain ⟨_,_,_,_,_,M,hz,_⟩ := hi i
    exact mem_closedBall_zero_iff.mpr (radius_two M.piece.gap.landing.parameter hz.1)
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hc := hC.comp hφ.tendsto_atTop
  have hu := root_fixed_limit hw hc hz (Eventually.of_forall fun i => hi (φ i))
  obtain ⟨i,hi'⟩ := ((hc.prodMk_nhds hz).eventually (hp z hu)).exists
  exact he (φ i) (hi' (hi (φ i)))

theorem root_multiplier (hw : WakeData α β m w) {S : Set ℂ} (hs : S ∈ 𝓝 1) :
    ∀ᶠ c in 𝓝 w, ∀ z, OtherFixed α β m c z → value (m+1) (c,z) ∈ S := by
  apply root_specialization hw
  intro z hz
  have ht := (joint_continuity (m+1)).2.tendsto (w,z)
  rw [hz.2.2] at ht
  exact (ht.eventually hs).mono fun _ h _ => h

theorem tendsto_root_multiplier {ι : Type} {l : Filter ι} {C Z : ι → ℂ}
    (hw : WakeData α β m w) (hc : Tendsto C l (𝓝 w))
    (hf : ∀ᶠ i in l, OtherFixed α β m (C i) (Z i)) :
    Tendsto (fun i => value (m+1) (C i,Z i)) l (𝓝 1) := by
  intro S hs
  exact ((hc.eventually (root_multiplier hw hs)).and hf).mono fun i hi => hi.1 _ hi.2

/-- Every point of the formal parabolic cycle supports the same
extension of the inverse multiplier map. -/
theorem root_branch (hr : IsRoot n J w) (hg : DiskChart n J g) (hz : UnitTime w z n) :
    Branch n w z 1 g ∧ Shape n w z 1 g := by
  obtain ⟨b,hb,hJ⟩ := hr.1
  subst J
  obtain ⟨G,hG⟩ := extension hz.1 hb
  obtain ⟨a,ha,_⟩ := hG.boundary 1 norm_one
  rw [root_chart_value hr (chart_of_extension hz.1 hG)] at ha
  have h₁ : NeutralReturn n w z := ⟨hz.1,hz.2.1,by rw [hz.2.2,norm_one]⟩
  have h₂ : NeutralReturn n w a := ⟨hz.1,ha.fixed,by rw [ha.mult,norm_one]⟩
  obtain ⟨j,_,hj⟩ := same_neutral_orbit h₁ h₂
  have hc : Continuous (shiftMark j) := continuous_fst.prodMk (joint_continuity j).1
  have hm := (shift_sheet hz.1 b j).closure hc ha.mark
  change (w,(quadraticMap w)^[j] a) ∈ closure (sheet n b) at hm
  rw [← hj] at hm
  obtain ⟨_,_,hi,han,_⟩ := hg.holomorphic
  exact (landing_identification hz.1 hg.inside (fun _ hl => han _ (hi hl)) norm_one
    ⟨ha.edge,hm,hz.2.1,hz.2.2⟩).2

/-- The same holomorphic disk chart recovers nearby parameters in
the wake from the unmarked multiplier, even on the repelling side. -/
theorem root_chart_capture (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : DiskChart (m+1) J g) :
    ∀ᶠ c in 𝓝[≠] w, ∀ z, OtherFixed α β m c z → g (value (m+1) (c,z)) = c := by
  have ht : ∀ᶠ c in 𝓝 w, ∀ z, OtherFixed α β m c z → c ≠ w → g (value (m+1) (c,z)) = c := by
    apply root_specialization hw
    intro z hz
    filter_upwards [(root_branch hr hg hz).1.captures] with p hp
    exact fun h hn => hp hn h.period
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht,self_mem_nhdsWithin] with c hc hn z hz
  exact hc z hz hn

end LeanLibrary.Tuning
