module

public import LeanLibrary.ComplexDynamics.RepellingPath.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnSecants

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

def orbitSecant (n : ℕ) (c y z : ℂ) :=
  ∏ i ∈ Finset.range n, ((quadraticMap c)^[i] y + (quadraticMap c)^[i] z)

def movingFactor (n : ℕ) (P Z : ℂ → ℂ) (w : ℂ × ℂ) :=
  orbitSecant n (P w.1) (Z w.1 + w.2) (Z w.1)

def movingMap (n : ℕ) (P Z : ℂ → ℂ) (t v : ℂ) :=
  (quadraticMap (P t))^[n] (Z t + v) - Z t

def powerJump (q : ℕ) (z : ℂ) := 1 - (z^q)⁻¹

def jumpMap (n q : ℕ) (P Z : ℂ → ℂ) (w : ℂ × ℂ) :=
  powerJump q (movingFactor n P Z w)

end LeanLibrary.ReturnSecants
