module

public import LeanLibrary.ComplexDynamics.CuspSeparation.Unique

/-! CuspSeparation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspSeparation

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.CuspInterior
variable {z w u v : ℂ} {r B : ℝ} {S : Set ℂ} {n : ℕ}

local notation "Q" => quadraticMap (1/4)

/-- Continuous bounded logarithms on all iterates force a singleton.
In particular the direction of a containing half-plane may vary with
the iterate. -/
theorem rigidity (hs : IsPreconnected S)
    (hh : ∀ i : ℕ, ∃ L, Chart S (Q^[i]) L B) : S.Subsingleton := by
  choose L hL using hh
  intro z hz w hw
  have he (i : ℕ) := compare hs (hL i) (hL (i+1))
    (fun t _ => iterate_succ_apply' Q i t) hz hw
  have h := unique (X := fun i => L i z) (Y := fun i => L i w)
    (fun i => ⟨(hL i).half z hz,(hL i).bound z hz⟩)
    (fun i => ⟨(hL i).half w hw,(hL i).bound w hw⟩) he
  have hh' := congrArg Complex.exp h
  rw [(hL 0).value z hz,(hL 0).value w hw] at hh'
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hh'

theorem radii : ∃ B : ℝ, ∀ z ∈ frontier (filled (1/4)), ∀ i : ℕ,
    1 ≤ ‖2*Q^[i] z‖ ∧ ‖2*Q^[i] z‖ ≤ B := by
  obtain ⟨B,hB⟩ := (filled_compact (1/4)).bddAbove_image
    (f := fun z => ‖2*z‖) (by fun_prop)
  refine ⟨B,fun z hz i => ?_⟩
  have hi := hz.2
  rw [interior_basin] at hi
  have hl : 1/2 ≤ ‖Q^[i] z‖ := le_of_not_gt fun h => hi ⟨i,(petal z i).mpr h⟩
  have hc : z ∈ filled (1/4) := (filled_compact _).isClosed.closure_subset hz.1
  refine ⟨?_,hB (mem_image_of_mem _ ((filled_iter_iff _ _ i).mpr hc))⟩
  rw [norm_mul,Complex.norm_ofNat]
  linarith

/-- The iterate selection in the Julia-set case of Kapiamba (v1),
Lemma 3.4, without using a boundary parametrization at the cusp. -/
theorem opposite (hs : IsPreconnected S) (hi : S ⊆ frontier (filled (1/4)))
    (hn : S.Nontrivial) :
    ∃ i : ℕ, (∃ z ∈ S, (Q^[i] z).im < 0) ∧ (∃ w ∈ S, 0 < (Q^[i] w).im) := by
  obtain ⟨B,hB⟩ := radii
  by_contra h
  apply (Set.not_subsingleton_iff.mpr hn)
  refine rigidity (B := B+2*Real.pi) hs fun i =>
    half_chart ((differentiable_quadraticMap _).continuous.iterate _).continuousOn
      (fun z hz => hB z (hi hz) i) ?_
  by_cases hh : ∃ z ∈ S, (Q^[i] z).im < 0
  · exact Or.inr fun w hw => le_of_not_gt fun he => h ⟨i,hh,w,hw,he⟩
  exact Or.inl fun z hz => le_of_not_gt fun he => hh ⟨z,hz,he⟩

end LeanLibrary.CuspSeparation
