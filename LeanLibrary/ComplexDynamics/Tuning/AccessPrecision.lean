module

public import LeanLibrary.ComplexDynamics.Tuning.BinaryPrecision

/-! Full angular rigidity across different parameters and straightening charts. -/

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
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.CharacteristicPair
open LeanLibrary.ParabolicWake LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem shifted_cantor (hu : u ∈ angularCantor α β m) :
    squareIter (m+1) u ∈ angularCantor α β m := by
  simpa only [Nat.mul_one] using cantor_forward hu 1

namespace AccessMap

variable {G : ℂ ≃ₜ ℂ} {B : ℂ → ℂ} {a e : ℂ}
  (h : AccessMap α β m c d H A)
  (hw : WakeData α β m w)
  (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
  (h' : AccessMap α β m a e G B)
  (hg : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) V) e G)

include h hw hh in
theorem bit (hu : u ∈ angularCantor α β m) (hn : (A u)^2 ≠ 1) :
    circleBit (A u) = readDigit α β m u := by
  have he : A u ≠ -1 := fun h => hn (by rw [h]; norm_num)
  rw [h.read hw hh hu hn,circleBit,ite_eq_right he]

include h hw hh h' hg in
theorem same_bit (hu : u ∈ angularCantor α β m) :
    circleBit (A u) = circleBit (B u) := by
  have he (v : ℂ) (hv : v ∈ angularCantor α β m) : A v = 1 ↔ B v = 1 :=
    (h.anchor_iff hw hh hv).trans (h'.anchor_iff hw hg hv).symm
  have hs : (A u)^2 = 1 ↔ (B u)^2 = 1 := by
    rw [← h.step _ hu,← h'.step _ hu,he _ (shifted_cantor hu)]
  by_cases hn : (A u)^2 = 1
  · have hb := hs.mp hn
    by_cases hz : A u = 1
    · rw [hz,(he u hu).mp hz]
    have hn' := mt (he u hu).mpr hz
    rw [← one_pow (2 : ℕ),sq_eq_sq_iff_eq_or_eq_neg] at hn hb
    rw [hn.resolve_left hz,hb.resolve_left hn']
  rw [h.bit hw hh hu hn,h'.bit hw hg hu (mt hs.mpr hn)]

include h hw hh h' hg in
theorem identification (hu : u ∈ angularCantor α β m) : A u = B u := by
  obtain ⟨s,hs,hs'⟩ := normalized_direction (h.unit hu)
  obtain ⟨t,ht,ht'⟩ := normalized_direction (h'.unit hu)
  suffices s = t by rw [← hs',← ht',this]
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / dist s t) (show (1:ℝ) < 2 by norm_num)
  apply (binary_precision (k := k) hs ht ?_).not_ge
  · exact ((div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ (dist_pos.mpr hn)).mp hk)).le
  intro i _
  rw [hs',ht',← h.iterate hu,← h'.iterate hu]
  exact h.same_bit hw hh h' hg (cantor_forward hu _)

include h hw hh h' hg in
theorem decode (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m)
    (he : A u = B v) (hn : avoidsAnchor (A u)) : u = v := by
  have hn' : avoidsAnchor (B v) := he ▸ hn
  apply angular_unique hw hu hv
  intro k
  rw [h.read_word hw hh hu hn,h'.read_word hw hg hv hn',he]

include h hw hh in
theorem aperiodic (hu : u ∈ angularCantor α β m)
    (hi : Injective fun i => squareIter i u) : avoidsAnchor (A u) := by
  intro i he
  rw [← h.iterate hu] at he
  have hp := (endpoint_fixed hw ((h.anchor_iff hw hh (cantor_forward hu _)).mp he)).eq
  rw [← square_comp] at hp
  have hh' := hi hp
  omega

include h hw hh in
theorem prefix_precision (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m)
    (h1 : squareIter k (A u) ≠ 1) (h2 : squareIter k (A v) ≠ 1)
    (he : digits α β m k u = digits α β m k v)
    {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hs' : direction s = A u) (ht' : direction t = A v) : dist s t < 1 / 2^k := by
  apply binary_precision (k := k) hs ht
  intro i hi
  have hb (a : ℂ) (ha : a ∈ angularCantor α β m) (hn : squareIter k (A a) ≠ 1) :
      circleBit (squareIter i (A a)) = digits α β m k a ⟨i,hi⟩ := by
    unfold digits
    simp only [iter_squareIter]
    rw [← h.iterate ha]
    apply h.bit hw hh (cantor_forward ha _)
    rw [h.iterate ha]
    intro hx
    apply hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    rw [show k = i+1+j from hj,square_comp (i+1) j,square_comp i 1]
    simp only [squareIter,pow_one] at hx ⊢
    rw [hx,one_pow]
  rw [hs',ht',hb u hu h1,hb v hv h2,he]

end AccessMap

end LeanLibrary.Tuning
