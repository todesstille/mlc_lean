module

public import LeanLibrary.ComplexDynamics.Schleicher.PeriodicContinuum

/-! First exit: if a continuum leaves a copy, some point of the continuum
inside that copy straightens to the cusp or to a parameter whose critical
orbit lands on a fixed point. -/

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
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier LeanLibrary.FiniteCutCore
open LeanLibrary.FiniteSeparation LeanLibrary.CriticalVisits
variable {K E C : Set ℂ}
open LeanLibrary.MovingReturnBoundary LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.ReturnMembership
open LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ExteriorLogarithm

/-- Work at the first return test violated anywhere on C. The point
of contact passes all previous tests. It passes every later one because
the next return is exactly the fixed vertex. -/
theorem first_contact (hw : WakeData α β m w) (hc : IsPreconnected C) (hk : IsCompact C)
    (hi : C ⊆ mandelbrotSet) (hx : x ∈ C) (ht : x ∈ returnLocus α β m w)
    (he : ¬ C ⊆ returnLocus α β m w) :
    ∃ z ∈ C, z ∈ returnLocus α β m w ∧
      (z = w ∨ ∃ j : ℕ, returnSample m (j+1) z = wakeMark α z) := by
  by_contra hn
  have hh (j : ℕ) : C ⊆ sampleRegion α β m j w := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have h₀ : C ⊆ C ∩ sampleRegion α β m j w := by
        apply closed_whole hc inter_subset_left
          (hk.isClosed.inter (sample_compact hw j).isClosed) ⟨x,hx,mem_iInter.mp ht j⟩
        rintro z ⟨hz,hs⟩
        have hne : z ≠ w := fun h =>
          hn ⟨z,hz,h.symm ▸ (return_locus_compact hw).2.2,Or.inl h⟩
        have ho : z ∈ openWake α β w := (hs.resolve_left hne).1.2
        obtain ⟨_,U,_,_,G⟩ := milnor_geometry hw (hi hz) ho
        have ht' (i : ℕ) : z ∈ sampleRegion α β m i w ↔ returnSample m i z ∈ closure U :=
          (inside_sample hw (hi hz) ho).trans (test_by_piece G.marked)
        refine inter_mem self_mem_nhdsWithin (nhdsWithin_mono z hi
          (sample_neighborhood hw ho G.marked ((ht' j).mp hs) ?_))
        intro hb
        have hf := (sample_on_frontier G.marked hb).1
        refine hn ⟨z,hz,mem_iInter.mpr ?_,Or.inr ⟨_,hf⟩⟩
        intro i
        rcases lt_trichotomy i j with hl|rfl|hg
        · exact ih i hl hz
        · exact hs
        · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i from hg)
          apply (ht' i).mpr
          rw [hk,Nat.add_comm,returnSample,iterate_add_apply]
          change ((quadraticMap z)^[m+1])^[k] (returnSample m (j+1) z) ∈ closure U
          rw [hf]
          exact (trapped_cycle G.piece).vertex.2 k
      exact h₀.trans inter_subset_right
  exact he (fun z hz => mem_iInter.mpr fun j => hh j hz)

/-- This exceptional set is defined by the forward critical-value
orbit and the topology of the fixed point. -/
def contactParameters : Set ℂ :=
  insert (1/4) {d | ∃ b : ℂ, IsFixedPt (quadraticMap d) b ∧
    IsConnected (filled d \ {b}) ∧ ∃ n : ℕ, (quadraticMap d)^[n+1] d = b}

theorem straighten_contact (hw : WakeData α β m w) (hs : StraightensTo α β m w c d)
    (ht : c = w ∨ ∃ j : ℕ, returnSample m (j+1) c = wakeMark α c) :
    d ∈ contactParameters := by
  rcases hs with ⟨_,he⟩ | ⟨hne,hc,y,U,D,V,G,H,hH⟩
  · exact Or.inl he
  obtain ⟨j,hj⟩ := ht.resolve_left hne
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hh := (orbit_test hw ho G.marked).mp hc
  have he := value_normalization G.thick hh hH.topological
  have hv := trapped_cycle G.piece
  obtain ⟨_,_,hi,he'⟩ := hH.topological.conjugates
  refine Or.inr ⟨H (wakeMark α c),(he' _ (hi hv.vertex)).symm.trans (congrArg H hv.fixed),
    ?_,j,?_⟩
  · have hu := (punctured_value_phase G.piece G.thick hh).image H H.continuous.continuousOn
    rwa [image_sdiff H.injective,image_singleton,hH.topological.filled_image] at hu
  · obtain ⟨_,_,hi',hk⟩ := conjugate_power hH.topological
      ((differentiable_quadraticMap c).iterate _).continuous
      (image_subset_iff.mp hv.onto.subset) (j+1)
    have hl := hk c (hi' hh)
    rw [he] at hl
    exact hl.symm.trans (congrArg H hj)

/-- Every compact continuum in M that crosses the boundary of the copy
from inside to outside contains a specified kind of point *in* the copy.
The conclusion works for primitive and satellite prefixes alike. -/
theorem crossing_contact (P : Root) (hc : IsPreconnected C) (hk : IsCompact C)
    (hi : C ⊆ mandelbrotSet) (hx : x ∈ C) (ht : x ∈ P.locus) (he : ¬ C ⊆ P.locus) :
    ∃ d : mandelbrotSet, (d:ℂ) ∈ contactParameters ∧ (P.onM d:ℂ) ∈ C := by
  by_cases h : P = cusp
  · rw [h,cusp_locus] at he
    exact (he hi).elim
  have hw := (frame h).wake
  rw [P.locus_eq hw] at ht he
  obtain ⟨z,hz,hz',hf⟩ := first_contact hw hc hk hi hx ht he
  rw [← P.locus_eq hw,← P.range_onM] at hz'
  obtain ⟨d,rfl⟩ := hz'
  exact ⟨d,straighten_contact hw ((P.wake_action hw).mp (P.onM_spec d)) hf,hz⟩

end LeanLibrary.Schleicher
