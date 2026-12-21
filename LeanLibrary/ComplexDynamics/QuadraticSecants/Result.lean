module

public import LeanLibrary.ComplexDynamics.QuadraticSecants.Chord
public import LeanLibrary.ComplexDynamics.QuadraticSecants.Diagonal
public import LeanLibrary.ComplexDynamics.QuadraticSecants.Continuity
public import LeanLibrary.ComplexDynamics.QuadraticSecants.Factor
public import LeanLibrary.ComplexDynamics.QuadraticSecants.Neighborhood
public import LeanLibrary.ComplexDynamics.QuadraticSecants.Tube
public import LeanLibrary.ComplexDynamics.QuadraticSecants.LargeTime

public section
noncomputable section

namespace LeanLibrary.QuadraticSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion

variable {c : ℂ}

theorem secant_expansion (hs : postSeparated c) :
    ∃ n : ℕ, 0 < n ∧ ∃ U : Set ℂ, IsOpen U ∧ juliaBoundary c ⊆ U ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ U, expandsAt ((quadraticMap c)^[n]) ρ z := by
  obtain ⟨n,hn,hh⟩ := growth_witness hs
  obtain ⟨U,ho,hi,ρ,hr,he⟩ := chord_tube (f := fun z w => ‖chordFactor c n z w‖)
    (boundary_compact c) (fun x hx =>
      chord_neighborhood (chord_continuous c n) (by rw [chord_diagonal]; exact hh x hx))
  exact ⟨n,hn,U,ho,hi,ρ,hr,fun z hz w hw => chord_estimate
    (chord_identity c n z w) (he z hz w hw)⟩

end LeanLibrary.QuadraticSecants
