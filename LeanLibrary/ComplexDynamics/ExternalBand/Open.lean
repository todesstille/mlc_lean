module

public import LeanLibrary.ComplexDynamics.InletParentRay.Result

/-! Germs of external coordinates and projection of the two ends of a fundamental band. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalBand

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

/-- Local identities on all possible overlaps of a compact set
hold simultaneously on a neighborhood. Works with parameters. -/
theorem open_law {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {K : Set X} {d : X → X} {p : X → Prop}
    (hk : IsCompact K) (hd : Continuous d)
    (hp : ∀ x ∈ K, d x ∈ K → ∀ᶠ z in 𝓝 x, p z) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, d x ∈ V → p x := by
  let G := {x | ∀ᶠ z in 𝓝 x, p z}
  have hg : IsOpen G := isOpen_setOfPred_eventually_nhds
  have ha : IsClosed (d '' (K \ G)) := ((hk.diff hg).image hd).isClosed
  have hb : Disjoint (d '' (K \ G)) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,⟨hx,h⟩,rfl⟩ hy
    exact h (hp x hx hy)
  obtain ⟨A,B,hA,hB,hs,ht,hsep⟩ := normal_separation ha hk.isClosed hb
  refine ⟨B ∩ (G ∪ d ⁻¹' A),hB.inter (hg.union (hA.preimage hd)),?_,?_⟩
  · intro x hx
    refine ⟨ht hx,or_iff_not_imp_left.mpr fun hn => ?_⟩
    exact hs ⟨x,⟨hx,hn⟩,rfl⟩
  intro x hx hy
  rcases hx.2 with hx|hx
  · exact Eventually.self_of_nhds hx
  exact False.elim (Set.disjoint_left.mp hsep hx hy.1)

/-- An analytic external coordinate for a return map. The equation
is an identity of germs even if the band is closed. -/
structure Chart (f : ℂ → ℂ) (L : ℂ) (S : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ ψ S
  law : ∀ z ∈ S, L*z ∈ S → ∀ᶠ w in 𝓝 z, f (ψ w) = ψ (L*w)

theorem Chart.at_point (h : Chart f L S ψ) {z : ℂ} (hz : z ∈ S) (hw : L*z ∈ S) :
    f (ψ z) = ψ (L*z) := (h.law z hz hw).self_of_nhds

theorem Chart.restrict (h : Chart f L S ψ) (ht : T ⊆ S) :
    Chart f L T ψ :=
  ⟨h.analytic.mono ht,fun z hz hw => h.law z (ht hz) (ht hw)⟩

theorem from_open (hs : IsOpen S) (ha : AnalyticOnNhd ℂ ψ S)
    (hl : ∀ z ∈ S, L*z ∈ S → f (ψ z) = ψ (L*z)) : Chart f L S ψ := by
  refine ⟨ha,fun z hz hw => ?_⟩
  have ht : Continuous (fun x : ℂ => L*x) := by fun_prop
  filter_upwards [hs.mem_nhds hz,ht.continuousAt.preimage_mem_nhds (hs.mem_nhds hw)] with x hx hy
  exact hl _ hx hy

/-- All side conditions open on the band may be imposed on the
thickening. This includes avoiding a specified closed set. -/
theorem Chart.thicken (h : Chart f L S ψ) (hs : IsCompact S)
    (ht : IsOpen T) (hst : S ⊆ T) :
    ∃ V, IsOpen V ∧ S ⊆ V ∧ V ⊆ T ∧ Chart f L V ψ := by
  obtain ⟨A,hA,hsa,hp⟩ := open_law (p := fun z => f (ψ z) = ψ (L*z))
    (d := fun w => L*w) hs (by fun_prop) h.law
  have ho := hA.inter (ht.inter (isOpen_analyticAt ℂ ψ))
  exact ⟨_,ho,fun z hz => ⟨hsa hz,hst hz,h.analytic z hz⟩,fun _ hz => hz.2.1,
    from_open ho (fun _ hz => hz.2.2) (fun z hz hw => hp z hz.1 hw.1)⟩

end LeanLibrary.ExternalBand
