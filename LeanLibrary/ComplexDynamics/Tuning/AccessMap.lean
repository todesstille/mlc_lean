module

public import LeanLibrary.ComplexDynamics.Tuning.AccessTransfer

/-! A simultaneous map on the marked Cantor set, including backward orbits of both tips. -/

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
open LeanLibrary.WakePeriods LeanLibrary.RoomSeparation LeanLibrary.NeutralChords
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

/-- Only the restriction of `A` to the angular Cantor set is specified. -/
structure AccessMap (α β : ℝ) (m : ℕ) (c d : ℂ) (H : ℂ ≃ₜ ℂ) (A : ℂ → ℂ) : Prop where
  source : RayModel c (seriesAt c)
  target : RayModel d (seriesAt d)
  limit : ∀ u ∈ angularCantor α β m, AccessImage c d H u (A u)
  landing : ∀ u ∈ angularCantor α β m,
    A u ∈ allAccess (seriesAt d) (H (traceRay (seriesAt c) u))
  step : ∀ u ∈ angularCantor α β m, A (squareIter (m+1) u) = (A u)^2

theorem access_map_exists (M : Geometry c α β m x y U D V)
    (hc : RayModel c (seriesAt c)) (hd : RayModel d (seriesAt d))
    (hh : Straightens ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H) :
    ∃ A, AccessMap α β m c d H A := by
  have he (u : ℂ) (hu : u ∈ angularCantor α β m) :=
    hc.trace.landing u (cantor_unit hu)
  have hz (u : ℂ) (hu : u ∈ angularCantor α β m) :=
    cantor_lands M hc.parameter hu (he _ hu)
  choose! A ha hl using fun u hu => access_transfer hc.parameter hd hh (hz u hu)
    (show u ∈ allAccess _ _ from ⟨cantor_unit hu,he _ hu⟩)
  refine ⟨A,hc,hd,hl,ha,fun u hu => ?_⟩
  have hs : squareIter (m+1) u ∈ angularCantor α β m := by
    simpa only [Nat.mul_one] using cantor_forward hu 1
  exact (hl _ hs).unique ((hl _ hu).step hc.parameter hd.parameter hh (hz _ hu)
    ⟨cantor_unit hu,he _ hu⟩)

theorem StraightensTo.parabolic_access_map (hw : WakeData α β m w)
    (he : StraightensTo α β m w c d) (hc : c ≠ w) (hd : Parabolic n d) :
    ∃ y U D V H A, Geometry c α β m (wakeMark α c) y U D V ∧
      Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H ∧
      AccessMap α β m c d H A := by
  obtain ⟨J,hJ⟩ := seed_exists hw
  obtain ⟨_,hr,_⟩ := hJ.parabolic_lift hd he
  obtain ⟨_,_,y,U,D,V,M,H,hH⟩ := he.resolve_left fun h => hc h.1
  obtain ⟨A,hA⟩ := access_map_exists M (parabolic_model hr.2.2)
    (parabolic_model hd) hH.topological
  exact ⟨y,U,D,V,H,A,M,hH,hA⟩

namespace AccessMap

variable {A : ℂ → ℂ}

theorem unit (h : AccessMap α β m c d H A) (hu : u ∈ angularCantor α β m) :
    ‖A u‖ = 1 := (h.landing _ hu).1

theorem iterate (h : AccessMap α β m c d H A) (hu : u ∈ angularCantor α β m) (k : ℕ) :
    A (squareIter ((m+1)*k) u) = squareIter k (A u) := by
  induction k with
  | zero => simp [squareIter]
  | succ k ih =>
    rw [Nat.mul_succ,square_comp,h.step _ (cantor_forward hu _),ih,square_comp]
    simp [squareIter]

theorem tip (h : AccessMap α β m c d H A) (hu : u ∈ angularCantor α β m)
    (hz : Lands (seriesAt c) u z) : A u ∈ allAccess (seriesAt d) (H z) := by
  rw [← landing_unique (h.source.trace.landing _ (cantor_unit hu)) hz]
  exact h.landing _ hu

theorem same_tip (h : AccessMap α β m c d H A) (hu : u ∈ angularCantor α β m)
    (hv : v ∈ angularCantor α β m) (he : A u = A v) :
    traceRay (seriesAt c) u = traceRay (seriesAt c) v := by
  have h1 := (h.landing _ hu).2
  rw [he] at h1
  exact H.injective (landing_unique h1 (h.landing _ hv).2)

end AccessMap

end LeanLibrary.Tuning
