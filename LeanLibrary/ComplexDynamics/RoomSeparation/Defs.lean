module

public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RoomSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion

structure RayModel (c : ℂ) (g : ℂ → ℂ) : Prop where
  parameter : c ∈ mandelbrotSet
  trace : ContinuousLanding c g
  tails : uniformTails g
  regular : (0 : ℂ) ∉ juliaBoundary c

structure Room (c : ℂ) (U : Set ℂ) : Prop where
  opened : IsOpen U
  connected : IsConnected U
  inside : U ⊆ filled c
  bounded : Bornology.IsBounded U
  boundary : frontier U ⊆ juliaBoundary c

structure Cut (c : ℂ) (g : ℂ → ℂ) (x u v : ℂ) : Prop where
  pair : LandingPair c g x u v
  distinct : u ≠ v

def Gate (c : ℂ) (g : ℂ → ℂ) (U : Set ℂ) (b x : ℂ) : Prop :=
  x ∈ frontier U ∧ ∃ u v, Cut c g x u v ∧
    U ⊆ raySector g x v u ∧ b ∈ raySector g x u v

end LeanLibrary.RoomSeparation
