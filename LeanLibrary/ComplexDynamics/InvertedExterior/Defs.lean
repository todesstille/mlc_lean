module

public import LeanLibrary.ComplexDynamics.SimplePhases.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

structure FullContinuum (K : Set ℂ) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  outside : IsConnected Kᶜ
  zero : (0 : ℂ) ∈ K
  other : ∃ w ∈ K, w ≠ 0

def invDomain (K : Set ℂ) : Set ℂ := {z | z = 0 ∨ z⁻¹ ∉ K}

def invertRegion (B : Set ℂ) : Set ℂ := {z | z ≠ 0 ∧ z⁻¹ ∈ B}

end LeanLibrary.InvertedExterior
