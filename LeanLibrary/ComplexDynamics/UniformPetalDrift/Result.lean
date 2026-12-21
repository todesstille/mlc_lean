module

public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Add
public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Invert
public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Scale
public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Nonzero
public import LeanLibrary.ComplexDynamics.UniformPetalDrift.Neighborhood

public section
noncomputable section

namespace LeanLibrary.UniformPetalDrift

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

theorem drift_box {n q : ℕ} {P Z : ℂ → ℂ} {c x : ℂ} (h : RepellingApproach n q c x P Z) :
    ∃ A : ℂ, A ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ DriftBox q A (movingMap n P Z) r := by
  obtain ⟨A,ha,hs⟩ := space_jet h
  obtain ⟨r,hr,hb⟩ := real_box (two_estimates h.toMovingReturn (hs (1/16) (by norm_num)))
  refine ⟨A,ha,r,hr,?_⟩
  intro t ht ht' v hv hn
  obtain ⟨he,h1,h2⟩ := hb t ht ht' v hv
  exact drift_scaled ht (monomial_nonzero ha hn q) (reciprocal_image (A := A) (q := q) he)
    (sum_estimates h1 h2)

end LeanLibrary.UniformPetalDrift
