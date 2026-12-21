module

public import LeanLibrary.ComplexDynamics.CriticalPair.Cubic

/-! Both analytic inverses across the middle band, with continuous values at the marked vertex. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

def mateQ (y : ℂ) : ℂ := -16/27 - quadratic y

theorem mateQ_eq (y : ℂ) : Qzero (mateQ y) = y := by
  have he := quadratic_right y
  rw [mateQ,Qzero]
  rw [Qzero] at he
  linear_combination he

theorem mateQ_mark (y : ℂ) : mateQ y = quadratic y ↔ y = criticalValue := by
  constructor
  · intro he
    rw [mateQ] at he
    have hh : quadratic y = -8/27 := by linear_combination -1/2*he
    rw [← quadratic_right y,hh]
    norm_num [Qzero,criticalValue]
  · rintro rfl
    have he : 1 + 27/4 * criticalValue = 0 := by norm_num [criticalValue]
    rw [mateQ,quadratic,he,Complex.sqrt_zero];ring

theorem quadratic_only (he : Qzero x = y) : x = quadratic y ∨ x = mateQ y := by
  have hc := quadratic_right y
  have hh : (x-quadratic y)*(x-mateQ y) = 0 := by
    rw [mateQ];rw [Qzero] at he hc
    linear_combination 16/27*(he-hc)
  simpa only [mul_eq_zero,sub_eq_zero] using hh

variable {G H : ℂ → ℂ}

theorem firstOn (h : Principal f S G) : ContinuousOn G band := by
  intro y hy
  by_cases hn : y = criticalValue
  · subst y; exact h.boundary.insert.mono band_window
  exact (h.analytic y (hy.1.window hn)).continuousAt.continuousWithinAt

theorem quad_pair : Pair Qzero univ stepQ quadratic mateQ := by
  refine ⟨quad_branch,⟨principal_quadratic,fun _ hy => quad_safe hy⟩,
    ?_,?_,continuousOn_const.sub (firstOn principal_quadratic),?_,
    fun y _ => mateQ_mark y,fun _ hu _ => quadratic_only (stepQ_projects hu)⟩
  · intro y hy
    have he := quadratic_pulled (x := quadratic y) (by rw [quadratic_right]; exact band_allowed hy)
    rwa [quadratic_right] at he
  · intro y hy
    have he := quadratic_pulled (x := mateQ y) (by rw [mateQ_eq]; exact band_allowed hy)
    rwa [mateQ_eq] at he
  · intro y hy hn
    exact analyticAt_const.sub (principal_quadratic.analytic y (hy.1.window hn))

theorem pair_exists (hf : Based f S) : ∃ g G H, Pair f S g G H := by
  rcases hf with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · exact ⟨_,_,_,quad_pair⟩
  · exact ⟨_,_,_,cubic_pair hφ⟩

theorem projected_injective (h : Branch f S g) :
    InjOn (fun u => g u ^ 2) X := by
  intro u hu v hv he
  rcases h.chosen with ⟨_,rfl⟩|⟨φ,hφ,rfl⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact stepQ_injective hu hv he
    have hh := stepQ_pos hu
    change stepQ u = -stepQ v at he
    rw [he,neg_re] at hh
    linarith [stepQ_pos hv]
  · change step φ u ^ 2 = step φ v ^ 2 at he
    rw [step_sq _ hu,step_sq _ hv] at he
    exact pre_injective (on_base hu) (on_base hv) (hφ.normal.injOn (pre_mem hu) (pre_mem hv) he)

theorem opposite (h : Branch f S g) (hu : u ∈ X) (hv : -u ∈ X) :
    g u ^ 2 ≠ g (-u) ^ 2 := by
  intro he
  have hh := projected_injective h hu hv he
  exact hu.1 (by linear_combination 1/2*hh)

theorem Pair.both (h : Pair f S g G H) (hu : u ∈ X) (hv : -u ∈ X) (hy : u^2 ∈ band) :
    (g u ^ 2 = G (u^2) ∧ g (-u) ^ 2 = H (u^2)) ∨
    (g u ^ 2 = H (u^2) ∧ g (-u) ^ 2 = G (u^2)) := by
  have he := h.compatible u hu hy
  have hc := h.compatible _ hv (by rwa [neg_sq])
  rw [neg_sq] at hc
  have hn := opposite h.branch hu hv
  rcases he with he|he <;> rcases hc with hc|hc
  · exact (hn (he.trans hc.symm)).elim
  · exact Or.inl ⟨he,hc⟩
  · exact Or.inr ⟨he,hc⟩
  · exact (hn (he.trans hc.symm)).elim

end LeanLibrary.CriticalPair
