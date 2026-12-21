module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicSpaceJet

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

def petalMonomial (q : ℕ) (A v : ℂ) := A*v^q

end LeanLibrary.ParabolicSpaceJet
