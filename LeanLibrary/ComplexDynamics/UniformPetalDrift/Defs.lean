module

public import LeanLibrary.ComplexDynamics.ParabolicSpaceJet.Result

@[expose] public section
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

def petalRecip (q : ℕ) (A v : ℂ) := (petalMonomial q A v)⁻¹

def Drifts (q : ℕ) (t : ℝ) (W V : ℂ) : Prop :=
  ‖V - ((1-(q:ℂ)^2*(t:ℂ))*W - (q:ℂ))‖ ≤ (1+t*‖W‖)/16

def DriftBox (q : ℕ) (A : ℂ) (F : ℂ → ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t < r → ∀ v : ℂ, ‖v‖ < r → v ≠ 0 →
    Drifts q t (petalRecip q A v) (petalRecip q A (F t v))

end LeanLibrary.UniformPetalDrift
