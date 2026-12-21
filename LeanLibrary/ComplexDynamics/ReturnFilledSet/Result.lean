module

public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Shift
public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Height
public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Outside
public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Disk
public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Step
public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Trap

public section
noncomputable section

namespace LeanLibrary.ReturnFilledSet

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.ExteriorWitness LeanLibrary.DecreasingContinua
open LeanLibrary.NestedPlaneHulls
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedRay LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.SectorCoordinates LeanLibrary.SectorFrontier LeanLibrary.SectorCuts
open LeanLibrary.ExteriorSector LeanLibrary.SectorExterior LeanLibrary.FiniteBoundary LeanLibrary.DynamicalRays
open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm LeanLibrary.ClosedReturnMap LeanLibrary.FourRayReturn
open LeanLibrary.FilledSector
open LeanLibrary.MandelbrotConnected LeanLibrary.ExternalPotential LeanLibrary.ConnectedSublevel
open LeanLibrary.ReturnHeights LeanLibrary.ExternalUniformization
open LeanLibrary.SectorCollars
open LeanLibrary.CompactUnivalence LeanLibrary.ConformalPullback LeanLibrary.ClosedBranch
open LeanLibrary.TrappedReturn LeanLibrary.QuadraticDegree LeanLibrary.QuadraticPreimage
open LeanLibrary.UnivalentCollar
open LeanLibrary.OrbitCut
open LeanLibrary.RepellingDisk
open LeanLibrary.SheetNeighborhood
open LeanLibrary.SheetTarget
open LeanLibrary.StrictCollar
open LeanLibrary.FilledCollar
open LeanLibrary.ParameterRayCuts
open LeanLibrary.FullPlaneDomains
open LeanLibrary.FullTrappedSet LeanLibrary.ProperComponent
open LeanLibrary.FullPreimages
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnConnectivity LeanLibrary.FullPlaneDomains
open LeanLibrary.BufferedReturn

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U N : Set ℂ}

theorem sheet_invariant (h : ClosedReturn c g x a b m U y)
    (k : SheetNeighborhood c x m U (characteristicSector g x a b) N) :
    staysIn ((quadraticMap c)^[m+1]) N ⊆ trapped c (m+1) U := by
  intro z hz
  have hf := fun i => stays_filled h.gap.landing.left.chart (Nat.succ_pos m) k.bounded
    (stays_shift hz i)
  have he := fun i => bounded_step h k (hz i) (hf i)
  have hi : ∀ w ∈ staysIn ((quadraticMap c)^[m+1]) N,
      w ∈ closure (characteristicSector g x a b) := by
    intro w hw
    by_contra hn
    apply outside_impossible (base_point h.gap).1 k.expands hw
    refine outside_forever hw hn ?_
    intro i hs
    have hh := stays_filled h.gap.landing.left.chart (Nat.succ_pos m) k.bounded (stays_shift hw i)
    exact (bounded_step h k (hw i) hh hs).2
  refine ⟨hf 0,?_⟩
  intro i
  have ht := hi _ (stays_shift hz (i+1))
  rw [Function.iterate_succ_apply'] at ht
  exact (he i ht).1

theorem exact_restriction (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U) :
    ∃ D V, BufferedMap c (m+1) D V ∧
      staysIn ((quadraticMap c)^[m+1]) D = trapped c (m+1) U := by
  obtain ⟨N,k⟩ := sheet_neighborhood h hr
  obtain ⟨D,V,hd,hi,hj⟩ := buffered_return h k hc
  refine ⟨D,V,hd,Subset.antisymm ?_ (trap_stays hi)⟩
  exact fun _ hz => sheet_invariant h k (fun i => hj (hz i))

end LeanLibrary.ReturnFilledSet
