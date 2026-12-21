module

public import LeanLibrary.ComplexDynamics.ReturningHalfPlane.Result

/-! A common pair of actual iterates on an entire phase domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrbitClockIdentity

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

/-- No common indices need to be specified in advance. -/
theorem rigidity (hs : IsPreconnected S) (hi : (interior S).Nonempty)
    {F G : ℕ → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (F i) S) (hg : ∀ j, AnalyticOnNhd ℂ (G j) S)
    (h : ∀ s ∈ S, ∃ i j, F i s = G j s) :
    ∃ i j, EqOn (F i) (G j) S := by
  by_contra hn
  let Z (i j : ℕ) := {s | s ∈ S ∧ F i s - G j s = 0}
  have hz (i j : ℕ) : (Z i j).Countable := by
    by_cases hm : (Z i j).Nonempty
    · obtain ⟨x,hx,he⟩ := hm
      apply isolated (f := fun z => F i z - G j z) ((hf i).sub (hg j)) hs _ 0
      by_contra! hh
      exact hn ⟨i,j,fun y hy => sub_eq_zero.mp ((hh y hy x hx).trans he)⟩
    rw [not_nonempty_iff_eq_empty.mp hm]
    exact countable_empty
  have hc : S.Countable := by
    refine (countable_iUnion (fun i => countable_iUnion (hz i))).mono ?_
    intro x hx
    obtain ⟨i,j,he⟩ := h x hx
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hx,sub_eq_zero.mpr he⟩⟩
  obtain ⟨x,hx,hx'⟩ := (hc.dense_compl ℂ).exists_mem_open isOpen_interior hi
  exact hx (interior_subset hx')

theorem orbit_analytic (hc : AnalyticOnNhd ℂ c S) (hf : AnalyticOnNhd ℂ f S)
    (i : ℕ) : AnalyticOnNhd ℂ (fun s => (quadraticMap (c s))^[i] (f s)) S := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    intro s hs
    simp only [iterate_succ_apply',quadraticMap]
    exact ((ih s hs).pow 2).add (hc s hs)

theorem same_times (hs : IsPreconnected S) (hi : (interior S).Nonempty)
    (hc : AnalyticOnNhd ℂ c S) (hf : AnalyticOnNhd ℂ f S) (hg : AnalyticOnNhd ℂ g S)
    (h : ∀ s ∈ S, related (c s) (f s) (g s)) :
    ∃ i j : ℕ, ∀ s ∈ S, (quadraticMap (c s))^[i] (f s) = (quadraticMap (c s))^[j] (g s) := by
  obtain ⟨i,j,he⟩ := rigidity hs hi (orbit_analytic hc hf) (orbit_analytic hc hg) h
  exact ⟨i,j,fun _ hs => he hs⟩

end LeanLibrary.OrbitClockIdentity
