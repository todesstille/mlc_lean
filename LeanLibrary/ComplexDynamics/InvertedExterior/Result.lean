module

public import LeanLibrary.ComplexDynamics.InvertedExterior.Pole
public import LeanLibrary.ComplexDynamics.InvertedExterior.Open
public import LeanLibrary.ComplexDynamics.InvertedExterior.Domain
public import LeanLibrary.ComplexDynamics.InvertedExterior.Connected
public import LeanLibrary.ComplexDynamics.InvertedExterior.Proper
public import LeanLibrary.ComplexDynamics.InvertedExterior.Frontier
public import LeanLibrary.ComplexDynamics.InvertedExterior.Exclude

public section
noncomputable section

namespace LeanLibrary.InvertedExterior

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages

variable {K : Set ℂ}

theorem inv_full (h : FullContinuum K) : filledHull (invDomain K) ⊆ invDomain K := by
  intro z hz
  by_contra hn
  obtain ⟨B,hb,hm,hk,hi⟩ :=
    hole_buffer (external_open h (inversion_avoids h.compact.isBounded)) hn hz
  have hd := continuum_no_buffer h hb (inversion_open hb)
    (invert_frontier (inversion_avoids (hk.isBounded.subset subset_closure))) hi
  have hz0 : z ≠ 0 := fun he => hn (Or.inl he)
  have hzK : z⁻¹ ∈ K := by
    by_contra he
    exact hn (Or.inr he)
  exact Set.disjoint_left.mp hd hzK ⟨inv_ne_zero hz0,by simpa using hm⟩

theorem inv_simple (h : FullContinuum K) :
    IsOpen (invDomain K) ∧ IsSimplyConnected (invDomain K) := by
  have ho := external_open h (inversion_avoids h.compact.isBounded)
  exact ⟨ho,TauCeti.isSimplyConnected_of_filledHull_subset ho (external_connected h ho)
    (inv_full h)⟩

end LeanLibrary.InvertedExterior
