module

public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RadialBranch

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots

def radiusPath (l t : ℂ) := l*(1+t)

def radialParameter (c l : ℂ) (g : ℂ → ℂ) (t : ℂ) := c + g (radiusPath l t)

def radialMark (l : ℂ) (b : ℂ → ℂ) (t : ℂ) := b (radiusPath l t)

structure MovingReturn (n q : ℕ) (c x : ℂ) (P Z : ℂ → ℂ) : Prop where
  positive : 0 < n
  order : 0 < q
  param : AnalyticAt ℂ P 0
  mark : AnalyticAt ℂ Z 0
  base : P 0 = c
  start : Z 0 = x
  realizes : ∀ᶠ t in 𝓝 (0:ℂ), (quadraticMap (P t))^[n] (Z t) = Z t ∧
    deriv ((quadraticMap (P t))^[n]) (Z t) = (1+t)^q

def EntersLocus (n : ℕ) (P : ℂ → ℂ) := ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (t:ℂ) ∈ locus n

end LeanLibrary.RadialBranch
