module

public import LeanLibrary.ComplexDynamics.Surgery.Smooth

/-! Straightening an escaping extension in all degrees, including disconnected filled sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial Asymptotics
variable {d : ℕ} {L : ℂ}

open LeanLibrary.ReturnFilledSet
variable {D E : Set ℂ} {P : ℂ[X]}

theorem straighten (e : Escape f g D E) (h : Piecewise g a b k) (hk : k < 1)
    (hi : ∀ z ∈ D, b z = 0) (ho : ∀ z ∈ E, b z = 0) (hl : Leading g d L)
    (hd : 2 ≤ d) (hL : L ≠ 0) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : ℂ[X]), Integrated g a b d L k H P ∧
      HybridStraightening f (staysIn f D) P H.toOpenPartialHomeomorph := by
  obtain ⟨hs,R,hr⟩ := e.sparse hi ho
  obtain ⟨H,P,hg⟩ := integrate h hk hs hr hl (by omega) hL
  exact ⟨H,P,hg,hg.hybrid hk hd e hi⟩

/-- It suffices to check a positive Jacobian on the closed transition
collar. Even the number of critical points in D is not an input. -/
theorem smooth_straightening (e : Escape f g D E) (hc : ContDiff ℝ 1 g)
    (hi : DifferentiableOn ℂ f D) (ho : ∀ z ∈ E, DifferentiableAt ℂ g z)
    (hj : ∀ z ∈ closure (D ∪ E)ᶜ, 0 < (fderiv ℝ g z).det)
    (hl : Leading g d L) (hd : 2 ≤ d) (hL : L ≠ 0) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : ℂ[X]) (k : ℝ≥0), k < 1 ∧
      Integrated g (first g) (second g) d L k H P ∧
      HybridStraightening f (staysIn f D) P H.toOpenPartialHomeomorph := by
  have hs : IsCompact (closure (D ∪ E)ᶜ) :=
    (e.outside.subset (compl_subset_compl.mpr subset_union_right)).isCompact_closure
  have hu : DifferentiableOn ℂ g D := hi.congr e.agrees.symm
  have hD (z) (hz : z ∈ D) := hu.differentiableAt (e.domain.mem_nhds hz)
  have he (z) (hz : z ∉ closure (D ∪ E)ᶜ) : DifferentiableAt ℂ g z := by
    have hm : z ∈ D ∪ E := not_not.mp (mt (fun h => subset_closure h) hz)
    exact hm.elim (hD z) (ho z)
  obtain ⟨k,hk,h⟩ := smooth_piecewise hc hs hj he
  obtain ⟨H,P,hg,hH⟩ := straighten e h hk (fun z hz => second_zero (hD z hz))
    (fun z hz => second_zero (ho z hz)) hl hd hL
  exact ⟨H,P,k,hk,hg,hH⟩

end LeanLibrary.Surgery
