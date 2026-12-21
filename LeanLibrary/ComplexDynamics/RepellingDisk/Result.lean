module

public import LeanLibrary.ComplexDynamics.RepellingDisk.Slope
public import LeanLibrary.ComplexDynamics.RepellingDisk.Growth
public import LeanLibrary.ComplexDynamics.RepellingDisk.Inverse
public import LeanLibrary.ComplexDynamics.RepellingDisk.Iterate
public import LeanLibrary.ComplexDynamics.RepellingDisk.Infinite
public import LeanLibrary.ComplexDynamics.RepellingDisk.Point

public section
noncomputable section

namespace LeanLibrary.RepellingDisk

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

theorem repelling_disk {f : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ f x)
    (hf : f x = x) (hd : 1 < ‖deriv f x‖) : ∃ r, ExpandingDisk f x r := by
  obtain ⟨L,hl,hs⟩ := repelling_ratio ha hd
  obtain ⟨r,hr,hg⟩ := slope_growth hf hs
  exact ⟨r,hr,hf,L,hl,hg⟩

theorem stays_at_vertex {f : ℂ → ℂ} {x z : ℂ} {r : ℝ} (h : ExpandingDisk f x r)
    (hs : ∀ i : ℕ, f^[i] z ∈ ball x r) : z = x := by
  obtain ⟨L,hl,he⟩ := h.growth
  exact dist_eq_zero.mp (bounded_expansion (R := r) hl dist_nonneg
    (fun i => (growth_orbit hl he hs i).trans (mem_ball.mp (hs i)).le))

theorem return_disk {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}
    (h : CharacteristicGap c g x a b m) (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) :
    ∃ r, ExpandingDisk ((quadraticMap c)^[m+1]) x r :=
  repelling_disk (entire_iterate c (m+1) x) (return_vertex h) hr

end LeanLibrary.RepellingDisk
