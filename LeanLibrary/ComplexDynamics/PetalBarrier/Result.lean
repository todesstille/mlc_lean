module

public import LeanLibrary.ComplexDynamics.PetalBarrier.Continuous
public import LeanLibrary.ComplexDynamics.PetalBarrier.Center
public import LeanLibrary.ComplexDynamics.PetalBarrier.Below
public import LeanLibrary.ComplexDynamics.PetalBarrier.Weak
public import LeanLibrary.ComplexDynamics.PetalBarrier.Radius
public import LeanLibrary.ComplexDynamics.PetalBarrier.Threshold
public import LeanLibrary.ComplexDynamics.PetalBarrier.Entry

public section
noncomputable section

namespace LeanLibrary.PetalBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier

theorem score_local {q : ℕ} {A : ℂ} {r : ℝ} (hq : 0 < q) (ha : A ≠ 0) (hr : 0 < r) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ t < δ, ∀ v : ℂ, 0 ≤ petalScore q A K t v → ‖v‖ < r := by
  obtain ⟨hd,hb⟩ := monomial_bound hq ha hr
  obtain ⟨K,hk,hl⟩ := score_threshold hd
  exact ⟨K,_,hk,hd,fun _ ht v hv => hb v (positive_small (w := petalMonomial q A v) hd hl ht hv)⟩

end LeanLibrary.PetalBarrier
