module

public import LeanLibrary.ComplexDynamics.InouShishikura.SecondDerivative
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section
noncomputable section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

def sourcePoint : ℂ := -1/3
def criticalValue : ℂ := -4/27
def criticalPoint (φ : ℂ → ℂ) := φ sourcePoint

/-- A representation with a specified source, used also for orbit containment. -/
structure Represents (h φ : ℂ → ℂ) : Prop where
  normal : IsNormalizer φ
  equation : EqOn (h ∘ φ) model domainV

end LeanLibrary.InouShishikuraDomain
