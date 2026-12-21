module

public import LeanLibrary.ComplexDynamics.Schleicher.Contact

/-! Tuning of periodic fibers when the original fiber misses the contact
parameters. Triviality transfers both ways away from the contact parameters. -/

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

/-- The outside-copy question has a witness in the *original* periodic
fiber. No assumptions on hyperbolicity, local connectivity, or the
shape of decorations occur in this implication. -/
theorem outside_obstruction (P : Root) (x : mandelbrotSet)
    (he : ¬ periodicFiber (P.onM x) ⊆ P.locus) :
    (periodicFiber x ∩ contactParameters).Nonempty := by
  have h := (P.onM x).property
  obtain ⟨d,hd,hs⟩ := crossing_contact P (periodic_connected h).isPreconnected
    (periodic_compact h) (fun _ hz => hz.1) (mem_periodic h)
    (by rw [← P.range_onM]; exact ⟨x,rfl⟩) he
  exact ⟨d,⟨d.2,mt (periodic_tuning P x d).mpr hs.2⟩,hd⟩

theorem fiber_transport (P : Root) (x : mandelbrotSet)
    (hx : Disjoint (periodicFiber x) contactParameters) :
    periodicFiber (P.onM x) =
      {z | ∃ y : mandelbrotSet, (y:ℂ) ∈ periodicFiber x ∧ (P.onM y:ℂ) = z} := by
  have hh : periodicFiber (P.onM x) ⊆ P.locus := by
    by_contra he
    obtain ⟨y,hy,hc⟩ := outside_obstruction P x he
    exact disjoint_left.mp hx hy hc
  rw [← periodic_inter_copy,inter_eq_self_of_subset_left hh]

theorem trivial_before (P : Root) (x : mandelbrotSet)
    (hf : periodicFiber (P.onM x) ⊆ {(P.onM x:ℂ)}) : periodicFiber x ⊆ {(x:ℂ)} := by
  intro y hy
  let z : mandelbrotSet := ⟨y,hy.1⟩
  have he : (P.onM z:ℂ) = (P.onM x:ℂ) := hf ⟨(P.onM z).2,mt (periodic_tuning P x z).mp hy.2⟩
  exact congrArg Subtype.val (P.closedEmbedding_onM.injective (Subtype.ext he))

/-- The forward implication here is unconditional. The reverse requires
only a hypothesis on the point, rather than a hypothesis on the fiber. -/
theorem trivial_periodic_iff (P : Root) (x : mandelbrotSet)
    (hx : (x:ℂ) ∉ contactParameters) :
    periodicFiber (P.onM x) ⊆ {(P.onM x:ℂ)} ↔ periodicFiber x ⊆ {(x:ℂ)} := by
  refine ⟨trivial_before P x,fun h => ?_⟩
  have hd : Disjoint (periodicFiber x) contactParameters :=
    disjoint_left.mpr fun y hy hc => hx ((show y = (x:ℂ) from h hy) ▸ hc)
  rw [fiber_transport P x hd]
  rintro _ ⟨y,hy,rfl⟩
  have he : y = x := Subtype.ext (h hy)
  rw [he]
  exact mem_singleton _

theorem deep_noncontact (hx : DeepReturns x) : x ∉ contactParameters := by
  rintro (he | ⟨b,hb,_,n,hn⟩)
  · obtain ⟨_,_,_,_,hw,_,ht,_⟩ := deep_nonroot hx 0
    exact return_not_cusp hw ht he
  · have hh : (quadraticMap x)^[n+1+1] x = (quadraticMap x)^[n+1] x := by
      rw [iterate_succ_apply',hn,hb.eq]
    exact Nat.succ_ne_self _ (critical_injective hx hh)

theorem deep_periodic_iff (P : Root) (x : mandelbrotSet) (hx : DeepReturns x) :
    periodicFiber (P.onM x) ⊆ {(P.onM x:ℂ)} ↔ periodicFiber x ⊆ {(x:ℂ)} :=
  trivial_periodic_iff P x (deep_noncontact hx)

/-- In this range the conclusion also holds for the full fiber defined
using both kinds of rational separation lines. -/
theorem trivial_after_tuning (P : Root) (x : mandelbrotSet)
    (hx : (x:ℂ) ∉ contactParameters) (hf : periodicFiber x ⊆ {(x:ℂ)}) :
    fiber (P.onM x) = {(P.onM x:ℂ)} ∧ ConnectedAtPoint mandelbrotSet (P.onM x) := by
  have ht := (fiber_subset_periodic (P.onM x).2).trans ((trivial_periodic_iff P x hx).mpr hf)
  exact ⟨Subset.antisymm ht (singleton_subset_iff.mpr (mem_fiber (P.onM x).2)),
    local_at_trivial_fiber (P.onM x).2 ht⟩

end LeanLibrary.Schleicher
