module

public import LeanLibrary.ComplexDynamics.Surgery.Integration
public import LeanLibrary.ComplexDynamics.ReturnFilledSet.Defs

/-! Orbit identification for the hybrid chart, with no connectedness assumption. -/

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

/-- The extension sends the complement of D into an escaping exterior
E. No roundness or smoothness of either boundary is required here. -/
structure Escape (f g : ℂ → ℂ) (D E : Set ℂ) : Prop where
  domain : IsOpen D
  bounded : IsBounded D
  agrees : EqOn f g D
  outside : IsBounded Eᶜ
  exit : MapsTo g Dᶜ E
  stable : MapsTo g E E
  escape : ∀ z ∈ E, Tendsto (fun n : ℕ => g^[n] z) atTop (cobounded ℂ)

theorem Escape.forward (e : Escape f g D E) {z : ℂ} (hz : z ∈ staysIn f D) (n : ℕ) :
    g^[n] z = f^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,e.agrees (hz n)]

theorem Escape.of_stays (e : Escape f g D E) {z : ℂ} (hz : ∀ n : ℕ, g^[n] z ∈ D) :
    z ∈ staysIn f D := by
  have he (n : ℕ) : f^[n] z = g^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih,e.agrees (hz n)]
  intro n
  exact he n ▸ hz n

theorem Escape.filled (e : Escape f g D E)
    (hi : Semiconj H g (fun z => P.eval z)) :
    H '' staysIn f D = P.filledJuliaSet := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    apply mem_filledJuliaSet_iff.mpr
    apply (e.bounded.isCompact_closure.image H.continuous).isBounded.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨g^[n] z,subset_closure (by rw [e.forward hz]; exact hz n),hi.iterate_right n z⟩
  intro w hw
  obtain ⟨z,rfl⟩ := H.surjective w
  refine ⟨z,e.of_stays ?_,rfl⟩
  intro n
  by_contra hn
  have hx := e.escape _ (e.exit (show g^[n] z ∈ Dᶜ from hn))
  have hl := (homeo_infinity H).comp hx
  obtain ⟨m,hm⟩ := (hl.eventually (isBounded_def.mp (mem_filledJuliaSet_iff.mp hw))).exists
  apply hm
  refine ⟨m+(n+1),?_⟩
  dsimp only [comp_apply]
  rw [← hi.iterate_right,iterate_add_apply,iterate_succ_apply' g n]

theorem Escape.sparse (e : Escape f g D E) (hd : ∀ z ∈ D, b z = 0)
    (he : ∀ z ∈ E, b z = 0) : SinglePass g b ∧
      ∃ R : ℝ, ∀ z ∉ closedBall (0:ℂ) R, ∀ n : ℕ, b (g^[n] z) = 0 := by
  obtain ⟨R,hR⟩ := e.outside.subset_closedBall 0
  exact ⟨fun z hz n => he _ (e.stable.iterate n (e.exit (show z ∈ Dᶜ from mt (hd z) hz))),
    R,fun z hz n => he _ (e.stable.iterate n (not_not.mp (mt (fun h => hR h) hz)))⟩

theorem Integrated.hybrid (h : Integrated g a b d L k H P) (hk : k < 1)
    (hd : 2 ≤ d) (e : Escape f g D E) (hb : ∀ z ∈ D, b z = 0) :
    HybridStraightening f (staysIn f D) P H.toOpenPartialHomeomorph := by
  obtain ⟨R,μ,p,u,v,_,hμ,_,hz,hp,_,hH⟩ := h.structureData
  have hP : 2 ≤ P.natDegree := h.degree.symm ▸ hd
  have hc : Chart f (staysIn f D) P H.toOpenPartialHomeomorph := by
    refine ⟨e.filled h.intertwines,D,e.domain,fun z hh => hh 0,subset_univ _,
      mapsTo_univ _ _,fun z hh => ?_⟩
    rw [e.agrees hh]
    exact h.intertwines z
  apply hH.hybrid hμ hk hp.le hP hc
  filter_upwards [ae_restrict_mem (hc.compact hP).isClosed.measurableSet] with z hh
  exact hz z fun n => hb _ (by rw [e.forward hh]; exact hh n)

end LeanLibrary.Surgery
