module

public import LeanLibrary.ComplexDynamics.SatellitePath.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingPath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents

structure RepellingApproach (n q : ℕ) (c x : ℂ) (P Z : ℂ → ℂ) : Prop
    extends MovingReturn n q c x P Z where
  petals : Dynamics.HasParabolicPetalNumber ((quadraticMap c)^[n]) x q
  enters : EntersLocus n P

end LeanLibrary.RepellingPath
