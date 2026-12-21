module

public import LeanLibrary.ComplexDynamics.EscapePaths.Puncture

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

/-- Local valence at most two, stated without assigning a multiplicity. -/
def Two (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, ∀ w ∈ U,
    f x = f y → f x = f w → x = y ∨ x = w ∨ y = w

theorem Two.congr {f : ℂ → ℂ} (h : Two g a) (he : f =ᶠ[𝓝 a] g) : Two f a := by
  obtain ⟨U,hU,hh⟩ := h
  refine ⟨_,inter_mem hU he,fun x hx y hy w hw he' he'' =>
    hh x hx.1 y hy.1 w hw.1 ?_ ?_⟩
  · exact hx.2.symm.trans (he'.trans hy.2)
  exact hx.2.symm.trans (he''.trans hw.2)

theorem Two.pre {f : ℂ → ℂ} (h : Two g (f a)) (hf : ContinuousAt f a)
    (hi : ∃ U ∈ 𝓝 a, InjOn f U) : Two (g ∘ f) a := by
  obtain ⟨U,hU,hg⟩ := h
  obtain ⟨V,hV,hi⟩ := hi
  refine ⟨_,inter_mem hV (hf.preimage_mem_nhds hU),?_⟩
  intro x hx y hy w hw he he'
  rcases hg _ hx.2 _ hy.2 _ hw.2 he he' with h|h|h
  · exact Or.inl (hi hx.1 hy.1 h)
  · exact Or.inr (Or.inl (hi hx.1 hw.1 h))
  · exact Or.inr (Or.inr (hi hy.1 hw.1 h))

theorem Two.post {f : ℂ → ℂ} (h : Two g a) (hg : ContinuousAt g a)
    (hi : ∃ U ∈ 𝓝 (g a), InjOn f U) : Two (f ∘ g) a := by
  obtain ⟨U,hU,hh⟩ := h
  obtain ⟨V,hV,hi⟩ := hi
  refine ⟨_,inter_mem hU (hg.preimage_mem_nhds hV),?_⟩
  exact fun x hx y hy w hw he he' => hh x hx.1 y hy.1 w hw.1
    (hi hx.2 hy.2 he) (hi hx.2 hw.2 he')

local notation "Q" => quadraticMap (1/4)

theorem two_quad (z : ℂ) : Two Q z := by
  refine ⟨univ,univ_mem,?_⟩
  intro x _ y _ w _ h h'
  rw [quadraticMap,quadraticMap,add_left_inj] at h h'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact Or.inl h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with hh|hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr (neg_injective (h.symm.trans hh)))

theorem regular_quad (h : ∀ i : ℕ, Q^[i] a ≠ 0) (k : ℕ) :
    ∃ U ∈ 𝓝 a, InjOn (Q^[k]) U := by
  have ha := ((differentiable_quadraticMap (1/4)).iterate k).analyticAt a
  apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mpr
  clear ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ']
    rw [((hasDerivAt_quadraticMap (1/4) _).comp a
      (((differentiable_quadraticMap (1/4)).iterate k) a).hasDerivAt).deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (h k)) ih

theorem origin_nonreturn (k : ℕ) : Q^[k] (Q 0) ≠ 0 := by
  have hh (n : ℕ) : Q^[n] 0 ∈ basin ∧ coord (Q^[n] 0) = n := by
    induction n with
    | zero => exact ⟨incoming_iff.mp ⟨_,FlightTransport.origin⟩,by
        rw [iterate_zero_apply,coord_eq FlightTransport.origin,Nat.cast_zero]⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨(basin_invariant _).mpr ih.1,by rw [abel ih.1,ih.2,Nat.cast_succ]⟩
  intro h
  have he := (hh (k+1)).2
  rw [iterate_succ_apply,h,coord_eq FlightTransport.origin] at he
  exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) he.symm

theorem two_iterate (k : ℕ) (z : ℂ) : Two (Q^[k]) z := by
  induction k generalizing z with
  | zero => exact ⟨univ,univ_mem,fun _ _ _ _ _ _ h _ => Or.inl h⟩
  | succ k ih =>
    rw [iterate_succ]
    have hc := (differentiable_quadraticMap (1/4) z).continuousAt
    by_cases hz : z = 0
    · subst z
      exact (two_quad 0).post hc (regular_quad origin_nonreturn k)
    apply (ih (Q z)).pre hc
    exact (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
      ((differentiable_quadraticMap (1/4)).analyticAt z)).mpr
      (by rw [(hasDerivAt_quadraticMap _ _).deriv]; exact mul_ne_zero two_ne_zero hz)

end LeanLibrary.EscapePaths
