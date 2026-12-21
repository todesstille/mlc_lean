module

public import LeanLibrary.ComplexDynamics.Tuning.AccessMap

/-! Separation and exact lifting of the two branches, without a choice of left and right. -/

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
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

namespace AccessMap

variable {A : ℂ → ℂ}

theorem one_step_inj (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m)
    (hp : squareIter (m+1) u = squareIter (m+1) v) (he : A u = A v) : u = v := by
  let a := traceRay (seriesAt c) u
  have hh : RayEnd c (seriesAt c) u a :=
    ⟨h.source.trace.chart,cantor_unit hu,h.source.trace.landing _ (cantor_unit hu)⟩
  have hh' : RayEnd c (seriesAt c) v a := by
    unfold a
    rw [h.same_tip hu hv he]
    exact ⟨h.source.trace.chart,cantor_unit hv,h.source.trace.landing _ (cantor_unit hv)⟩
  have h1 := ray_after hh h.source.parameter m
  have h2 := ray_after hh' h.source.parameter m
  have hn : (quadraticMap c)^[m] a ≠ 0 := by
    have hi := endpoint_boundary h1.chart.toExternalSeries h1.unit (landing_endpoint h1.landing)
    exact fun h0 => h.source.regular (h0 ▸ hi)
  apply cantor_injective hw (Nat.lt_succ_self m) hu hv
  have hp' : (squareIter m u)^2 = (squareIter m v)^2 := by
    rw [square_comp,square_comp] at hp
    simpa only [squareIter,pow_one] using hp
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hp').resolve_right
    (no_opposite_access h1.chart hn _ ⟨h1.unit,h1.landing⟩ _ ⟨h2.unit,h2.landing⟩)

theorem one_step_pair (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m) (hne : u ≠ v)
    (hp : squareIter (m+1) u = squareIter (m+1) v) : A u = -A v :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← h.step _ hu,← h.step _ hv,hp] :
    (A u)^2 = (A v)^2)).resolve_left fun he => hne (h.one_step_inj hw hu hv hp he)

theorem one_step_lift (h : AccessMap α β m c d H A) (hw : WakeData α β m w)
    (hu : u ∈ angularCantor α β m) (hv : v^2 = A u) :
    ∃ a ∈ angularCantor α β m, squareIter (m+1) a = u ∧ A a = v := by
  have hl (b : Bool) : ∃ a ∈ angularCantor α β m, squareIter (m+1) a = u ∧
      digits α β m 1 a = (fun _ => b) := by
    simpa only [Nat.mul_one] using (unique_prepend (N := 1) hw hu (fun _ => b)).exists
  obtain ⟨a,ha,ha',ha''⟩ := hl false
  obtain ⟨b,hb,hb',hb''⟩ := hl true
  have hn : b ≠ a := by
    rintro rfl
    have he := congrFun (hb''.symm.trans ha'') 0
    contradiction
  have he := h.one_step_pair hw hb ha hn (hb'.trans ha'.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show v^2 = (A a)^2 by rw [hv,← h.step _ ha,ha']) with h'|h'
  · exact ⟨a,ha,ha',h'.symm⟩
  exact ⟨b,hb,hb',he.trans h'.symm⟩

end AccessMap

end LeanLibrary.Tuning
