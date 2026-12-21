module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Result
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorRiemannMap

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback

structure OuterMap (K : Set ℂ) (f : ℂ → ℂ) : Prop where
  continuum : FullContinuum K
  normalized : IsNormalizedRiemannMapOn f (invDomain K) 0

def innerParam (K : Set ℂ) (f : ℂ → ℂ) := invFunOn f (invDomain K)

def outerPoint (K : Set ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := (innerParam K f z)⁻¹

def outerCoord (f : ℂ → ℂ) (w : ℂ) : ℂ := f w⁻¹

def SymmetricSet (K : Set ℂ) : Prop := ∀ w : ℂ, -w ∈ K ↔ w ∈ K

end LeanLibrary.ExteriorRiemannMap
