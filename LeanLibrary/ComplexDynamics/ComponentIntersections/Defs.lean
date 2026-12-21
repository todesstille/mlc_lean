module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ComponentIntersections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents

def shiftMark (j : ℕ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (w.1,(quadraticMap w.1)^[j] w.2)

/-- The only possible return labels above one exact neutral cycle. -/
def Label (p d : ℕ) (l u : ℂ) : Prop :=
  (p = d ∧ l = u) ∨ (l = 1 ∧ ∃ k : ℕ, 1 < k ∧ p = d*k ∧ IsPrimitiveRoot u k)

def Touch (p q : ℕ) (a b c : ℂ) : Prop :=
  c ∈ closure (region p a) ∧ c ∈ closure (region q b)

end LeanLibrary.ComponentIntersections
