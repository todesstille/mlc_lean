module

public import LeanLibrary.ComplexDynamics.FatouStrip.Result
public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

variable {f : ℂ → ℂ} {V : Set ℂ}

def project (P : PetalData f V) (z : ℂ) :=
  criticalValue * Complex.exp (-kappa * P.coord z)

def LeftPoint (P : PetalData f V) (a : ℂ) : Prop :=
  a ∈ P.region ∧ 1/2 ≤ (P.coord a).re ∧ (P.coord a).re ≤ 3/2

def Segment (f : ℂ → ℂ) (V : Set ℂ) (a : ℂ) (n : ℕ) : Prop :=
  ∀ j ≤ n, f^[j] a ∈ V

def Shift (P : PetalData f V) (a y : ℂ) (m : ℕ) : Prop :=
  P.coord y = P.coord a + m ∧ f^[m] a = y ∧ Segment f P.region a m

end LeanLibrary.PetalProjection
