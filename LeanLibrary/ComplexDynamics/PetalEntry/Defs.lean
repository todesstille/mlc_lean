module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalEntry

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate

def Escapes (h : ℂ → ℂ) (z : ℂ) : Prop :=
  (∀ n : ℕ, h^[n] z ≠ 0) ∧ Tendsto (fun n : ℕ => h^[n] z) atTop (𝓝 0)

def abscissa (h : ℂ → ℂ) (z : ℂ) (n : ℕ) := (transit h (h^[n] z)).re

end LeanLibrary.PetalEntry
