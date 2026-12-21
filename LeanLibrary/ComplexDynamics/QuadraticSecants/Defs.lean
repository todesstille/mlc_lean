module

public import LeanLibrary.ComplexDynamics.JuliaExpansion.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion

def chordFactor (c : ℂ) (n : ℕ) (z w : ℂ) :=
  ∏ i ∈ Finset.range n, ((quadraticMap c)^[i] z + (quadraticMap c)^[i] w)

def expandsAt (f : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : Prop :=
  ∀ w : ℂ, dist z w < ρ → 2 * dist z w ≤ dist (f z) (f w)

end LeanLibrary.QuadraticSecants
