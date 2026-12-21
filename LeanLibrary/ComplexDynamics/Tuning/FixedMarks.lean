module

public import LeanLibrary.ComplexDynamics.Tuning.LeastLog

/-! Identify both fixed points of the quadratic model and distinguish
them by the topology of the punctured filled set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.TrappedReturn LeanLibrary.SatelliteNesting
open LeanLibrary.MarkedStraightening LeanLibrary.MilnorGeometry LeanLibrary.SatelliteTower
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedWake LeanLibrary.ReturnLocus
open LeanLibrary.RationalLanding LeanLibrary.ExternalUniformization LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParameterRays LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.FourRayReturn LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open CriticalRay

variable {α β : ℝ} {a b c d t x y z u v w : ℂ} {m n : ℕ}
  {U D V J : Set ℂ} {A : ℂ → ℂ} {G H : ℂ ≃ₜ ℂ}
open LeanLibrary.RayPersistence LeanLibrary.FullPrimaryPortrait LeanLibrary.PhaseCoincidence
open LeanLibrary.MovingRayTurn LeanLibrary.ClosedRay
variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j k : ℕ} {S : ∀ i, LevelSector p B θ roots i}
open LeanLibrary.RationalAttachments
open LeanLibrary.SectorDoubling LeanLibrary.ExteriorSector LeanLibrary.SectorExterior
open LeanLibrary.OrientedSectors LeanLibrary.ExteriorLogarithm LeanLibrary.SectorComponents
open LeanLibrary.SectorProbe LeanLibrary.RayComplement LeanLibrary.SectorBound
open LeanLibrary.SectorBiholomorphism LeanLibrary.SectorFrontier

private theorem sector_witness {g : ℂ → ℂ}
    (h : LandingPair c g x (direction α) (direction β)) (hl : α < β) (hu : β < α+1) :
    ∃ z ∈ filled c \ {x}, z ∈ raySector g x (direction α) (direction β) := by
  obtain ⟨_,ht,z,hn,hz⟩ := rational_test h hl
  exact ⟨z,⟨end_inside hz,hn.symm⟩,filled_off_pair h.left h.right (end_inside hz) hn.symm,
    landing_inside h ht.1 ht.2 hu hz hn⟩

/-- Two distinct rays with this landing pair split the filled set.
Each open sector contains a different landing point. -/
theorem landing_pair_divides {g : ℂ → ℂ}
    (h : LandingPair c g x (direction α) (direction β)) (hl : α < β) (hu : β < α+1) :
    ¬ IsPreconnected (filled c \ {x}) := by
  intro hc
  obtain ⟨y,hy,hy'⟩ := sector_witness h hl hu
  have he : direction (α+1) = direction α := by simpa using direction_periodic α 1
  have h' : LandingPair c g x (direction β) (direction (α+1)) := by
    rw [he]
    exact reverse_data h
  obtain ⟨z,hz,hz'⟩ := sector_witness h' hu (by linarith)
  rw [he] at hz'
  have hs := hc.subset_connectedComponentIn hy
    (fun _ hw => filled_off_pair h.left h.right hw.1 hw.2)
  rw [sector_component h hl hu hy'] at hs
  exact Set.disjoint_left.mp (sector_disjoint _ _ _ _) (hs hz) hz'

/-- The marked cycle separates the filled set even at its parabolic
attachment. -/
theorem finite_mark_divides (hc : c ∈ levelLocus S j) :
    (S j).f c ∈ filled c ∧ ¬ IsPreconnected (filled c \ {(S j).f c}) := by
  have hs := (S j).data
  have hg := hs.portrait _ ((return_locus_compact hs.wake).2.1 hc)
  exact ⟨end_inside hg.landing.left,landing_pair_divides hg.landing hg.lower hg.upper⟩

private theorem fixed_sum (hx : IsFixedPt (quadraticMap d) x)
    (hy : IsFixedPt (quadraticMap d) y) (hne : x ≠ y) : x+y = 1 := by
  have hh : (x-y)*(x+y-1) = 0 := by
    change x^2+d = x at hx
    change y^2+d = y at hy
    linear_combination hx - hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne))

/-- The two fixed points in the model are exactly the old vertex
and the next marked point, in this order. -/
theorem fixed_marks (h : SatelliteChain p B θ roots)
    (T : ShiftSectors S i) (hc : c ∈ levelLocus S (i+1))
    (hH : Surgery.Realizes ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d H) :
    H c = d ∧ H ((S (i+1)).f c) = (T 0).f d ∧
    IsConnected (filled d \ {H ((S i).f c)}) ∧
    ¬ IsPreconnected (filled d \ {(T 0).f d}) ∧
    H ((S i).f c) + (T 0).f d = 1 ∧
    ∀ z, IsFixedPt (quadraticMap d) z ↔ z = H ((S i).f c) ∨ z = (T 0).f d := by
  obtain ⟨hi,hne⟩ := earlier_level h hc (Nat.lt_succ_self i)
  obtain ⟨he,_,_,ho,hco⟩ := old_vertex hi hne hH.topological
  obtain ⟨_,ht,_,hz,_⟩ := marked_shift h T (k := 0) hc hH
  have hd := (finite_mark_divides ht).2
  have hp := (finite_mark (shifted_chain h S i) ht le_rfl).2.2.1
  have hn : IsFixedPt (quadraticMap d) ((T 0).f d) :=
    minimalPeriod_eq_one_iff_isFixedPt.mp (hp.trans (Nat.div_self (all_positive h _)))
  have hs := fixed_sum ho hn (fun hh => hd (hh ▸ hco.isPreconnected))
  refine ⟨he,hz,hco,hd,hs,fun z => ⟨fun hfix => ?_,?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun hne' =>
      add_right_cancel ((fixed_sum hfix ho hne').trans ((add_comm _ _).trans hs).symm)
  · rintro (rfl|rfl)
    · exact ho
    · exact hn

end LeanLibrary.Tuning
