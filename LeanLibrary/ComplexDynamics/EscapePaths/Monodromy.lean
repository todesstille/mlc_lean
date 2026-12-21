module

public import LeanLibrary.ComplexDynamics.EscapePaths.Lift

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
local notation "J" => unitInterval

/-- Monodromy with the entire image in the closed exterior. -/
theorem Sheet.monodromy (s : Sheet F D) (d : DisksAt F D 1)
    (f : C(A,ℂ)) (hf : ∀ t, f t ∉ D) (a : A) (e : chart F D k)
    (he : project F D k e = f a) :
    ∃! G : C(A,chart F D k), G a = e ∧ project F D k ∘ G = f := by
  let P := project F D k
  have q := s.local_chart k
  have ex (γ : C(J,A)) (h : γ 0 = a) :
      ∃ g : C(J,chart F D k), g 0 = e ∧ P ∘ g = f.comp γ :=
    s.path d _ (fun t => hf (γ t)) e (by simpa [h] using he)
  refine q.existsUnique_continuousMap_lifts f a e he ex ?_
  intro γ γ' g g' hγ hγ' hg hg' he₀ he₁ h1
  let α : Path a (γ 1) := ⟨γ,hγ,rfl⟩
  let β : Path a (γ 1) := ⟨γ',hγ',h1.symm⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic α β
  choose L hL hp using fun t => ex (H.eval t).toContinuousMap (H.eval t).source
  have h := q.monodromy_theorem (T2Space.isSeparatedMap P) (H.map f) L
    (fun t u => congrFun (hp t) u) (fun t => (hL t).trans (hL 0).symm) 1
  have hh : ⇑g = L 0 := by
    refine (T2Space.isSeparatedMap P).eq_of_comp_eq q.isLocallyInjective g.continuous
      (L 0).continuous ?_ 0 (hg.trans (hL 0).symm)
    change project F D k ∘ g = _
    rw [he₀]
    exact (show P ∘ L 0 = f.comp γ from by
      rw [hp]
      exact funext fun t => congrArg f (H.apply_zero t)).symm
  have hh' : ⇑g' = L 1 := by
    refine (T2Space.isSeparatedMap P).eq_of_comp_eq q.isLocallyInjective g'.continuous
      (L 1).continuous ?_ 0 (hg'.trans (hL 1).symm)
    change project F D k ∘ g' = _
    rw [he₁]
    exact (show P ∘ L 1 = f.comp γ' from by
      rw [hp]
      exact funext fun t => congrArg f (H.apply_one t)).symm
  exact (congrFun hh 1).trans (h.symm.trans (congrFun hh' 1).symm)

end LeanLibrary.EscapePaths
