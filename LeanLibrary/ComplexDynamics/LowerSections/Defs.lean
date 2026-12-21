module

public import LeanLibrary.ComplexDynamics.ConnectedTransition.Result
public import LeanLibrary.ComplexDynamics.ReflectedLift.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerSections

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.ConnectedTransition

variable {f : ℂ → ℂ} {V : Set ℂ}

def bottomSection (P : PetalData f V) : Set ℂ :=
  {z | LeftPoint P z ∧ (P.coord z).im ≤ -2}

def middleSection (P : PetalData f V) : Set ℂ :=
  {z | LeftPoint P z ∧ -2 ≤ (P.coord z).im ∧ (P.coord z).im ≤ 2}

def inPreimage (f : ℂ → ℂ) (V S : Set ℂ) (k : ℕ) : Set ℂ :=
  {z | (∀ i < k, f^[i] z ∈ V) ∧ f^[k] z ∈ S}

structure LowerData (P : PetalData f V) (k : ℕ) (B C : Set ℂ) (s : ℂ) : Prop where
  positive : 0 < k
  fixed : f s = s
  boundary : s ∈ closure B
  bottom : IsConnected B
  middle : IsConnected C
  meets : (B ∩ C).Nonempty
  backB : B ⊆ inPreimage f V (bottomSection P) k
  backC : C ⊆ inPreimage f V (middleSection P) k
  position : ∀ z ∈ B ∪ C, z ∈ P.region ∧ 1/2 < (P.coord z).re

end LeanLibrary.LowerSections
