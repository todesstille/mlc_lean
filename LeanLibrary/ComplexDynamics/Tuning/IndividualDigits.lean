module

public import LeanLibrary.ComplexDynamics.Tuning.IndividualMarks

/-! Individual access periods and the return-time digit coding. -/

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


open LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
variable {p q : ℕ} {ε : ℝ}

open LeanLibrary.ExternalInfinity LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap
open LeanLibrary.RadialAccess LeanLibrary.CircularCuts LeanLibrary.DiskRadical
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open scoped ComplexOrder
open LeanLibrary.FixedPairUniqueness

namespace Individual

variable (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
  (hd : d ∈ mandelbrotSet)
  (hH : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
  (hz : z ∈ trapped c (m+1) U) (hne : z ≠ x) (hf : (quadraticMap c)^[m+1] z = z)

include M hne hf hz in
theorem window (hu : u ∈ allAccess (seriesAt c) z) : u ∈ openWindows α β m := by
  have hn : z ∉ frontier U := by
    intro hi
    have hh : z ∈ frontier U ∩ filled c := ⟨hi,hz.1⟩
    rw [filled_tips M.marked.gap M.marked.piece] at hh
    rcases hh with h|h
    · exact hne h
    · exact hne (hf.symm.trans (by rw [show z = y from h,M.marked.piece.preimage]))
  exact (landing_windows M.marked hu hn).mp
    ((nonfrontier_closure M.marked.piece.degree.source hn).mp (trapped_inside hz))

private theorem different {a b s t : ℂ}
    (ha : AccessImage c d H a s) (hb : AccessImage c d H b t)
    (hn : s ≠ t) : a ≠ b := by
  rintro rfl
  exact hn (ha.unique hb)

include hw M hd hH hz hne hf in
theorem read (hu : u ∈ allAccess (seriesAt c) z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) : readDigit α β m u = targetBit v := by
  obtain ⟨ha,hb,hx,hy⟩ := individual_marks hw M hd hH
  have h₁ : 1 ≠ v := by
    rintro rfl
    exact hne (H.injective (landing_unique hv.2 hx))
  have h₂ : v ≠ -1 := by
    rintro rfl
    have hh := H.injective (landing_unique hv.2 hy)
    exact hne (hf.symm.trans (by rw [hh,M.marked.piece.preimage]))
  have h₃ : (-1:ℂ) ≠ 1 := by norm_num
  have ht := oriented_transfer M.marked.gap.landing.parameter hd hH.plane
    (image_outside hH.topological) hz.1 (show H z ∈ filled d by
      rw [← hH.topological.filled_image]; exact mem_image_of_mem H hz)
  exact read_of_order hw (window M hz hne hf hu)
    (ht.cyclic_order (ha.radial M.marked.gap.landing.left.unit norm_one)
      (him.radial hu.1 hv.1) (hb.radial M.marked.piece.left.unit (by simp))
      (different ha him h₁) (different him hb h₂) (different hb ha h₃) h₁ h₂ h₃)

include M hd hH hz hf in
theorem step (hu : u ∈ allAccess (seriesAt c) z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) (i : ℕ) :
    squareIter ((m+1)*i) u ∈ allAccess (seriesAt c) z ∧
    squareIter i v ∈ allAccess (seriesAt d) (H z) ∧
    AccessImage c d H (squareIter ((m+1)*i) u) (squareIter i v) := by
  have hc := M.marked.gap.landing.parameter
  induction i with
  | zero => simpa [squareIter] using And.intro hu (And.intro hv him)
  | succ i ih =>
    obtain ⟨_,_,hi,he⟩ := hH.topological.conjugates
    have hh := he _ (hi hz)
    rw [hf] at hh
    have hs := ray_after (show RayEnd c (seriesAt c) _ z from
      ⟨chosen_chart hc,ih.1.1,ih.1.2⟩) hc (m+1)
    have ht := next_end (ray_after (show RayEnd d (seriesAt d) _ (H z) from
      ⟨chosen_chart hd,ih.2.1.1,ih.2.1.2⟩) hd 1)
    rw [hf] at hs
    rw [← hh] at ht
    rw [Nat.mul_succ,square_comp,square_succ i v]
    exact ⟨⟨hs.unit,hs.landing⟩,⟨ht.unit,ht.landing⟩,
      ih.2.2.step hc hd hH.topological hz ih.1⟩

include hw M hd hH hz hne hf in
theorem decode {a : ℂ} (hu : u ∈ allAccess (seriesAt c) z)
    (ha : a ∈ allAccess (seriesAt c) z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (hi : AccessImage c d H u v) (hj : AccessImage c d H a v) : u = a := by
  have hn (i : ℕ) : ((quadraticMap c)^[m+1])^[i] z ≠ x := by
    rwa [((show IsFixedPt _ _ from hf).iterate i).eq]
  have hc := M.marked.gap.landing.parameter
  apply angular_unique hw (trapped_access M hc hz hu hn) (trapped_access M hc hz ha hn)
  intro k
  funext j
  obtain ⟨hu',hv',hi'⟩ := step M hd hH hz hf hu hv hi j.val
  obtain ⟨ha',_,hj'⟩ := step M hd hH hz hf ha hv hj j.val
  simp only [digits,iter_squareIter]
  exact (read hw M hd hH hz hne hf hu' hv' hi').trans
    (read hw M hd hH hz hne hf ha' hv' hj').symm

include hw M hd hH hz hne hf in
/-- All access periods at the nonvertex fixed point are preserved exactly
in return units. The maps need not have globally continuous ray landing. -/
theorem period_iff (hu : u ∈ allAccess (seriesAt c) z) (hv : v ∈ allAccess (seriesAt d) (H z))
    (him : AccessImage c d H u v) (k : ℕ) :
    squareIter ((m+1)*k) u = u ↔ squareIter k v = v := by
  obtain ⟨hu',_,hi⟩ := step M hd hH hz hf hu hv him k
  constructor
  · intro he
    rw [he] at hi
    exact hi.unique him
  · intro he
    rw [he] at hi
    exact decode hw M hd hH hz hne hf hu' hu hv hi him

end Individual

end LeanLibrary.Tuning
