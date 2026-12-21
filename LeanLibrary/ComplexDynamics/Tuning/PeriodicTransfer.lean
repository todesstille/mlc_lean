module

public import LeanLibrary.ComplexDynamics.Tuning.AccessReading

/-! A canonical identification of all nonconstant periodic addresses with periodic target angles. -/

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

theorem periodic_avoids (hn : 0 < n) (hv : periodicDirection n v) (he : v ≠ 1) :
    avoidsAnchor v := by
  intro i hi
  have hp : IsPeriodicPt (squareIter 1) n v := by
    change (squareIter 1)^[n] v = v
    rw [iter_squareIter,one_mul,hv.2]
  have ht : (squareIter 1)^[i] v = 1 := by
    rw [iter_squareIter,one_mul,hi]
  exact he ((fixed_hit hn hp (i := i) (by rw [ht]; simp [IsFixedPt,squareIter])).symm.trans ht)

namespace AccessMap

variable (h : AccessMap α β m c d H A)
  (hw : WakeData α β m w)
  (hh : Surgery.Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)

include h hw hh in
theorem periodic_grid (hn : 0 < n) :
    BijOn A (returnAngles α β m n \ {direction β}) (↑(directions n) : Set ℂ) := by
  have hm : MapsTo A (returnAngles α β m n \ {direction β}) (↑(directions n) : Set ℂ) :=
    fun _ hu => (mem_directions hn).mpr (h.periodic hu.1)
  have hi : InjOn A (returnAngles α β m n \ {direction β}) := by
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩ he
    by_cases hz : A a = 1
    · have h1 := (h.anchor_iff hw hh ha.2).mp hz
      have h2 := (h.anchor_iff hw hh hb.2).mp (he.symm.trans hz)
      exact (show a = direction α from h1.resolve_right ha').trans
        (show b = direction α from h2.resolve_right hb').symm
    have ha1 := periodic_avoids hn (h.periodic ha) hz
    have hb1 := periodic_avoids hn (h.periodic hb) (he.symm.trans_ne hz)
    exact (word_realized hw hn _).unique ⟨ha,h.read_word hw hh ha.2 ha1 n⟩
      ⟨hb,by rw [h.read_word hw hh hb.2 hb1,he]⟩
  refine ⟨hm,hi,?_⟩
  exact (eq_of_subset_of_ncard_le (image_subset_iff.mpr hm) (by
    rw [hi.ncard_image,ncard_sdiff_singleton_of_mem (edges_return hw (by simp)),
      angular_count hw hn,ncard_coe_finset,LeanLibrary.PeriodicDirections.count_directions hn])
      (Finset.finite_toSet _)).symm.subset

include h hw hh in
theorem periodic_identification {G : ℂ ≃ₜ ℂ} {B : ℂ → ℂ} {a e : ℂ}
    (h' : AccessMap α β m a e G B)
    (hg : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) V) e G)
    (hn : 0 < n) (hu : u ∈ returnAngles α β m n) : A u = B u := by
  by_cases hz : A u = 1
  · exact hz.trans (h'.endpoint hw ((h.anchor_iff hw hh hu.2).mp hz)).symm
  obtain ⟨b,hb,hb'⟩ := (h'.periodic_grid hw hg hn).2.2
    (show A u ∈ (↑(directions n) : Set ℂ) from (mem_directions hn).mpr (h.periodic hu))
  have ha := periodic_avoids hn (h.periodic hu) hz
  have ha' := periodic_avoids hn (h'.periodic hb.1) (hb'.trans_ne hz)
  have hbu : b = u := (word_realized hw hn _).unique
    ⟨hb.1,by rw [h'.read_word hw hg hb.1.2 ha',hb']⟩ ⟨hu,h.read_word hw hh hu.2 ha n⟩
  exact hb'.symm.trans (congrArg B hbu)

end AccessMap

end LeanLibrary.Tuning
