module

public import LeanLibrary.ComplexDynamics.Tuning.FreeTuning

/-! Composition on closed components and compatible lifts at their limit points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.BoundaryExtension LeanLibrary.MilnorGeometry LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicComponents
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicBoundary LeanLibrary.ClosedComponents

namespace Root

variable {P Q X : Root} {D K : Set ℂ} {F G : ℂ → ℂ} {x y z t : ℂ}

/-- Inverse straightening, with the trivial portrait acting by identity. -/
def Acts (P : Root) (x y : ℂ) : Prop := by
  classical
  exact if h : P = cusp then x = y else (frame h).graph x y

@[simp] theorem cusp_acts : cusp.Acts x y ↔ x = y := by simp [Acts]

theorem acts_iff (h : P ≠ cusp) : P.Acts x y ↔ (frame h).graph x y := by
  unfold Acts
  rw [dite_eq_right h]

theorem acts_point (P Q : Root) : P.Acts (P.tune Q).point Q.point := by
  by_cases h : P = cusp
  · simp [h]
  exact (acts_iff h).mpr (tune_spec h Q)

theorem acts_unique (P : Root) (hy : y ∈ componentUnion) : ∃! x, P.Acts x y := by
  by_cases h : P = cusp
  · simp [h]
  simp only [acts_iff h]
  exact union_unique (frame h).wake hy

theorem point_mem (P : Root) : P.point ∈ componentUnion := by
  obtain ⟨D,hD,_⟩ := unique_root_component P.parabolic
  exact ⟨_,D,hD.1,hD.2.1.1⟩

theorem lift_root (h : P ≠ cusp) (hD : IsRoot Q.time D Q.point)
    (hK : IsRoot (P.tune Q).time K (P.tune Q).point) :
    ExactLift (frame h).a (frame h).b (frame h).m P.point Q.time K D := by
  obtain ⟨J,hJ,_⟩ := component_lift (frame h).wake hD.1
  obtain ⟨r,hr,_⟩ := unique_root hJ.source
  obtain ⟨f,hf⟩ := uniformization_closed hJ.source
  obtain ⟨g,hg⟩ := uniformization_closed hD.1
  have he := (hJ.fibers f g hf hg 1 (by simp [closedDisk]) r).mpr (root_chart_value hr hf).symm
  rw [root_chart_value hD hg] at he
  have he' := (parabolic_tuning (frame h).wake Q.parabolic).unique he (tune_spec h Q)
  rw [he', (frame h).length, ← tune_time] at hr
  rwa [(unique_root_component (P.tune Q).parabolic).unique hK hr]

/-- Every multiplier value, including boundary values at attachments.
There is no bound on the periods of the source and target. -/
theorem chart_action (hD : IsRoot Q.time D Q.point)
    (hK : IsRoot (P.tune Q).time K (P.tune Q).point)
    (hF : DiskChart (P.tune Q).time K F) (hG : DiskChart Q.time D G) (ht : t ∈ closedDisk) :
    P.Acts x (G t) ↔ x = F t := by
  by_cases h : P = cusp
  · subst P
    rw [cusp_tune] at hK hF
    rw [(unique_root_component Q.parabolic).unique hK hD] at hF
    rw [cusp_acts,(chart_germ hF hG ht).eq_of_nhds]
  rw [acts_iff h]
  rw [tune_time,← (frame h).length] at hF
  exact (lift_root h hD hK).fibers F G hF hG t ht x

/-- Associativity on the union of all individual component closures. -/
theorem component_action (P Q : Root) (hy : y ∈ componentUnion) (x : ℂ) :
    (P.tune Q).Acts x y ↔ ∃ z, P.Acts x z ∧ Q.Acts z y := by
  obtain ⟨n,D,hD,hy⟩ := hy
  obtain ⟨r,hr,_⟩ := unique_root hD
  let R : Root := ⟨r,n,hr.2.2⟩
  have hr' : IsRoot R.time D R.point := hr
  obtain ⟨K,hK,_⟩ := unique_root_component (Q.tune R).parabolic
  obtain ⟨J,hJ,_⟩ := unique_root_component (P.tune (Q.tune R)).parabolic
  obtain ⟨F,hF⟩ := uniformization_closed hJ.1
  obtain ⟨G,hG⟩ := uniformization_closed hK.1
  obtain ⟨H,hH⟩ := uniformization_closed hr'.1
  obtain ⟨t,ht,rfl⟩ := (chart_image hH).2.1.symm.subset hy
  have h1 := chart_action (P := P) (Q := Q.tune R) (x := x) hK hJ hF hG ht
  rw [← tune_assoc] at hJ hF
  rw [chart_action (P := P.tune Q) hr' hJ hF hH ht,← h1]
  simp only [chart_action (P := Q) hr' hK hG hH ht, exists_eq_right]

/-- Even testing composition at the single parameter 1/4 forces the product. -/
theorem product_unique (P Q X : Root)
    (h : ∀ x, X.Acts x cusp.point ↔ ∃ z, P.Acts x z ∧ Q.Acts z cusp.point) :
    X = P.tune Q := by
  have hg (A : Root) : A.Acts A.point cusp.point := by
    simpa using acts_point A cusp
  apply point_injective
  exact (X.acts_unique cusp.point_mem).unique (hg X)
    ((h _).mpr ⟨_,acts_point P Q,hg Q⟩)

end Root

end LeanLibrary.Tuning
