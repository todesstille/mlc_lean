module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Defs

public section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

theorem equal_roots {S : Set ℂ} {f g : ℂ → ℂ} {c w : ℂ}
    (hs : IsPreconnected S) (hw : w ∈ S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (he : ∀ z ∈ S, quadraticMap c (f z) = quadraticMap c (g z))
    (hn : ∀ z ∈ S, quadraticMap c (f z) ≠ c) (h0 : f w = g w) :
    EqOn f g S := by
  -- BEGIN PROOF
  have hgn (z : ℂ) (hz : z ∈ S) : g z ≠ 0 := by
    intro hg0
    apply hn z hz
    rw [he z hz, hg0]
    simp [quadraticMap_def]
  have hmap : MapsTo (fun z => f z / g z) S ({1, -1} : Set ℂ) := by
    intro z hz
    have hsq := he z hz
    rw [quadraticMap_def, quadraticMap_def] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel hsq) with h | h
    · simp [h, div_self (hgn z hz)]
    · simp [h, neg_div_self (hgn z hz)]
  have hd : IsDiscrete ({1, -1} : Set ℂ) := ((finite_singleton (-1 : ℂ)).insert 1).isDiscrete
  intro z hz
  have hc := hs.constant_of_mapsTo hd (hf.div hg hgn) hmap hz hw
  change f z / g z = f w / g w at hc
  rw [h0, div_self (hgn w hw)] at hc
  exact div_eq_one_iff_eq (hgn z hz) |>.mp hc
  -- END PROOF

end LeanLibrary.ImmediateRegion
