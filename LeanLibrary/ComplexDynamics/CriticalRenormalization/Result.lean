module

public import LeanLibrary.ComplexDynamics.CriticalRenormalization.Zero
public import LeanLibrary.ComplexDynamics.CriticalRenormalization.Iterate
public import LeanLibrary.ComplexDynamics.CriticalRenormalization.Period
public import LeanLibrary.ComplexDynamics.CriticalRenormalization.First
public import LeanLibrary.ComplexDynamics.CriticalRenormalization.Inside

public section
noncomputable section

namespace LeanLibrary.CriticalRenormalization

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
open LeanLibrary.ReturnFilledSet
open LeanLibrary.PolynomialLikeReturn
open LeanLibrary.ConformalTarget
open LeanLibrary.CriticalPhase
open LeanLibrary.ClosedPullback

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem factored_restriction (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U) :
    ∃ D V, BufferedMap c (m+1) D V ∧ c ∈ D ∧
      ConformalOn ((quadraticMap c)^[m]) D ((quadraticMap c) ⁻¹' V) ∧
      staysIn ((quadraticMap c)^[m+1]) D = trapped c (m+1) U := by
  obtain ⟨N,k⟩ := sheet_neighborhood h hr
  obtain ⟨L,hl,hb,hi,hs⟩ := strict_collar h k
  have ht := trapped_in_sheet h k
  obtain ⟨V,hv,hc',hK,hw,he⟩ := select_component hl (trapped_connected h hc) hc
    (fun _ hz => hb (ht hz).2)
  have he' := hw.trans (interior_subset.trans hi)
  have hg := degree_on_target k hv.opened hv.connected hc' he'
  have hd := trap_before_return (N := N) (fun _ hz => (ht hz).1) hK
  have hf := strict_component (collar_strict_hull k hl hi hs) he hw (hd hc) hg.connected
  exact ⟨_,V,bounded_degree hg hv hf,hd hc,factor_on_target (restrict_chart k) hv.opened he',
    exact_on_sheet h k hd inter_subset_left⟩

theorem critical_restriction (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U) :
    ∃ D V, QuadraticLike ((quadraticMap c)^[m+1]) D V ∧
      (0 : ℂ) ∈ staysIn ((quadraticMap c)^[m+1]) D ∧
      staysIn ((quadraticMap c)^[m+1]) D = phase c (trapped c (m+1) U) m := by
  obtain ⟨D,V,hd,hc',k,he⟩ := factored_restriction h hr hc
  refine ⟨_,_,critical_phase hd hc' k,?_,?_⟩
  · rw [stays_preimage,he]
    exact zero_on_phase hc
  · rw [stays_preimage,he]
    exact (lift_trapped h).symm

theorem milnor_renormalizable (h : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U) :
    Renormalizable (m+1) c := by
  obtain ⟨D,V,hq,hz,_⟩ := critical_restriction h hr hc
  exact ⟨D,V,hq,hz⟩

end LeanLibrary.CriticalRenormalization
