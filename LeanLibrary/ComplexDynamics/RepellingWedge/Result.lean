module

public import LeanLibrary.ComplexDynamics.RepellingWedge.Radius

/-! A common inverse on the glued domain with the physical source retained. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingWedge

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

open LeanLibrary.CriticalInverse

variable {S : Set ℂ}

/-- Both the physical source and the actual sheet are recorded. -/
structure Branch (f : ℂ → ℂ) (S : Set ℂ) (g : ℂ → ℂ) : Prop where
  based : Based f S
  analytic : AnalyticOnNhd ℂ g X
  inj : InjOn g X
  maps : MapsTo g X X
  source : ∀ u ∈ X, g u ^ 2 ∈ S
  equation : ∀ u ∈ X, f (g u ^ 2) = u^2
  chosen : (f = Qzero ∧ g = stepQ) ∨ ∃ φ, Represents f φ ∧ g = step φ

theorem cubic_branch (h : Represents f φ) : Branch f (φ '' domainV) (step φ) :=
  ⟨Or.inr ⟨φ,h,rfl⟩,step_analytic h.normal,step_injective h.normal,step_maps h.normal,
    fun _ hu => (step_projects h hu).1,fun _ hu => (step_projects h hu).2,
    Or.inr ⟨φ,h,rfl⟩⟩

theorem quad_branch : Branch Qzero univ stepQ :=
  ⟨Or.inl ⟨rfl,rfl⟩,stepQ_analytic,stepQ_injective,stepQ_maps,
    fun _ _ => mem_univ _,fun _ hu => stepQ_projects hu,Or.inl ⟨rfl,rfl⟩⟩

theorem branch_exists (hf : Based f S) : ∃ g, Branch f S g := by
  rcases hf with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · exact ⟨_,quad_branch⟩
  · exact ⟨_,cubic_branch hφ⟩

theorem Branch.projected (hg : Branch f S g) (hu : u ∈ X) :
    F f (project (g u)) = project u := by
  rw [F, project,div_div_cancel₀ (by norm_num : (-4:ℂ) ≠ 0),hg.equation u hu,project]

theorem Branch.iterate (hg : Branch f S g) (n : ℕ) :
    MapsTo (g^[n]) X X ∧ AnalyticOnNhd ℂ (g^[n]) X ∧ InjOn (g^[n]) X := by
  refine ⟨hg.maps.iterate n,?_,hg.inj.iterate hg.maps n⟩
  induction n with
  | zero => exact fun _ _ => analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact fun _ hu => (hg.analytic _ (hg.maps.iterate n hu)).comp (ih _ hu)

theorem Branch.physical (hg : Branch f S g) (n : ℕ) (hu : u ∈ X) :
    f^[n] (g^[n] u ^ 2) = u^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ' g,comp_apply,iterate_succ,comp_apply,hg.equation _ (hg.maps.iterate n hu),ih]

end LeanLibrary.RepellingWedge
