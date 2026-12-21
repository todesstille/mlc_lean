module

public import LeanLibrary.ComplexDynamics.Schleicher.GapCut

/-! The decoration theorem for quadratic tuning. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.ParabolicRoots
open LeanLibrary.Tuning.Root LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicDirections

variable {x y z u v r : ℂ} {B U : Set ℂ}
variable {P : Root} {a b d : ℂ} {n : ℕ}
variable {K E : Set ℂ}
variable {i : ℕ}
variable {l q p : ℝ} {F : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}

/-- The landing point and both rational directions are part of the
specification. No connector through an interior component is allowed. -/
def RationalWall (r : ℂ) (B : Set ℂ) : Prop :=
  ∃ a b : ℚ, direction (a:ℝ) ≠ direction (b:ℝ) ∧ ParameterLands (direction a) r ∧
    ParameterLands (direction b) r ∧ B = closedTrace (direction a) r ∪ closedTrace (direction b) r

theorem RationalWall.line (h : RationalWall r B) : Line B := by
  obtain ⟨a,b,hn,ha,hb,rfl⟩ := h
  exact ⟨a,b,r,r,{r},hn,ha,hb,Or.inl ⟨rfl,rfl⟩,
    (union_eq_self_of_subset_right (singleton_subset_iff.mpr (Or.inl (Or.inl rfl)))).symm⟩

theorem RationalWall.meets (h : RationalWall r B) : mandelbrotSet ∩ B = {r} := by
  obtain ⟨a,b,_,ha,_,rfl⟩ := h
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨tip_member (direction_norm _) ha,Or.inl (mem_insert _ _)⟩)
  rintro z ⟨hz,he⟩
  by_contra hn
  exact he.elim (away_from_trace (direction_norm _) hz hn) (away_from_trace (direction_norm _) hz hn)

theorem RationalWall.off (h : RationalWall r B) (hx : x ∈ mandelbrotSet) (hn : x ≠ r) : x ∉ B :=
  fun hb => hn (h.meets.subset ⟨hx,hb⟩)

/-- The attachment set is fixed before the choice of an outside point. -/
def tunedTips (P : Root) : Set ℂ :=
  {z | ∃ d : mandelbrotSet, (d:ℂ) ∈ attachmentTips ∧ (P.onM d:ℂ) = z}

theorem tunedTips_iff (P : Root) (d : mandelbrotSet) :
    (P.onM d:ℂ) ∈ tunedTips P ↔ (d:ℂ) ∈ attachmentTips := by
  refine ⟨?_,fun h => ⟨d,h,rfl⟩⟩
  rintro ⟨e,he,h⟩
  rwa [← show e = d from P.closedEmbedding_onM.injective (Subtype.ext h)]

theorem tunedTips_subset (P : Root) : tunedTips P ⊆ P.locus := by
  rintro _ ⟨d,_,rfl⟩
  rw [← P.range_onM]
  exact ⟨d,rfl⟩

theorem tunedTips_root (P : Root) : P.point ∈ tunedTips P :=
  ⟨⟨1/4,cusp_parameter⟩,Or.inl rfl,P.onM_cusp⟩

theorem tunedTips_other (P : Root) :
    tunedTips P \ {P.point} =
      {z | ∃ d : mandelbrotSet, (d:ℂ) ∈ dyadicTips ∧ (P.onM d:ℂ) = z} := by
  ext z
  constructor
  · rintro ⟨⟨d,h,rfl⟩,hn⟩
    refine ⟨d,?_,rfl⟩
    rcases h with h|h
    · exact (hn (by rw [show d = ⟨1/4,cusp_parameter⟩ from Subtype.ext h,P.onM_cusp]
                    exact mem_singleton _)).elim
    exact h
  rintro ⟨d,h,rfl⟩
  refine ⟨⟨d,Or.inr h,rfl⟩,fun hn => ?_⟩
  have he : d = ⟨1/4,cusp_parameter⟩ :=
    P.closedEmbedding_onM.injective (Subtype.ext ((show (P.onM d:ℂ) = P.point from hn).trans
      P.onM_cusp.symm))
  obtain ⟨u,hu,hn',⟨i,hi⟩,hl⟩ := h
  exact dyadic_not_root hu hn' hi (landing_in_impression hu hl) cusp (congrArg Subtype.val he)

theorem tunedTips_class (P : Root) (h : z ∈ tunedTips P) (hn : z ≠ P.point) :
    PostcriticallyFinite z ∧ NoReturn z ∧ ∀ n : ℕ, ¬ Parabolic n z := by
  obtain ⟨d,hd,rfl⟩ := (tunedTips_other P).subset ⟨h,hn⟩
  obtain ⟨hf,hr⟩ := tuned_dyadic_misiurewicz P d hd
  refine ⟨hf,hr,?_⟩
  intro n hp
  obtain ⟨i,p,hp',hh⟩ := finite_relation hf
  have hi : IsIntegral ℤ (P.onM d:ℂ) := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
    (Polynomial.aeval_X _) (show i < p+i by omega) (by rw [iterate_add_apply,hh.eq])
  exact integral_not_root hi ⟨_,n,hp⟩ rfl

/-- Separation from the entire copy except the specified attachment. -/
def CutsOff (X : Set ℂ) (r : ℂ) (B : Set ℂ) (x : ℂ) : Prop :=
  x ∉ B ∧ ∀ y ∈ X, y ≠ r → y ∉ B ∧ y ∉ connectedComponentIn Bᶜ x

theorem RationalWall.unique_contact (hb : RationalWall r B) (hr : r ∈ P.locus)
    (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) (hs : CutsOff P.locus r B x) :
    closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩ P.locus = {r} := by
  obtain ⟨d,⟨_,he,_⟩,_⟩ := decoration_component P hx hn
  rw [he]
  congr 1
  obtain ⟨ht,hi⟩ := he.symm.subset (mem_singleton _)
  by_contra h
  obtain ⟨hy,hc⟩ := (hs.2 _ hi h)
  apply cut_excludes (cut_edge hb.line.closed) hy hc
  exact closure_mono (connectedComponentIn_mono (F := mandelbrotSet \ P.locus) x (fun y hz =>
    hb.off hz.1 (fun e => hz.2 (e.symm ▸ hr)))) ht

/-- One pair per attachment, fixed independently of the exterior
parameter. It cuts off precisely the components with that contact. -/
theorem attachment_wall (hp : P ≠ cusp) (hr : r ∈ tunedTips P) :
    ∃ B, RationalWall r B ∧ ∀ x ∈ mandelbrotSet, x ∉ P.locus →
      (CutsOff P.locus r B x ↔
        closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩ P.locus = {r}) := by
  have ht := tunedTips_subset P hr
  obtain ⟨d,hd,rfl⟩ := hr
  have hw := (frame hp).wake
  obtain ⟨a,U,H,A,hh,ha⟩ := reference_access hw
  obtain ⟨u,v,h⟩ := tip_pair hw ha hh hd
  obtain ⟨⟨l,rfl⟩,hl⟩ := lift_tip_angle hw ha hh d h.left h.angle
  obtain ⟨⟨q,rfl⟩,hq⟩ := lift_tip_angle hw ha hh d h.right (h.equal ▸ h.angle)
  let B := closedTrace (direction l) (P.onM d) ∪ closedTrace (direction q) (P.onM d)
  have hb : RationalWall (P.onM d) B := ⟨l,q,h.ne,hl,hq,rfl⟩
  refine ⟨_,hb,fun x hx hn => ⟨hb.unique_contact ht hx hn,?_⟩⟩
  intro he
  obtain ⟨e,_,K,hk⟩ := decoration P hx hn
  have he' : e = d := P.closedEmbedding_onM.injective
    (Subtype.ext (singleton_eq_singleton_iff.mp ((hk.closure_eq hn).symm.trans he)))
  subst e
  have hne : x ≠ (P.onM d:ℂ) := fun h => hn (h.symm ▸ ht)
  exact ⟨hb.off hx hne,fun y hy hy' =>
    ⟨hb.off (P.locus_subset hy) hy',h.separates hp hw ha hh d hk hne y hy hy'⟩⟩

/-- Schleicher, math/9902156, Theorem 3.1 for quadratic tuning.
The explicit set is the image of the cusp and all nonzero dyadic
tips. Removal of an arbitrary subset is allowed simultaneously. -/
theorem decoration_theorem (P : Root) :
    (tunedTips P).Countable ∧ tunedTips P ⊆ P.locus ∧ P.point ∈ tunedTips P ∧
    Parabolic P.time P.point ∧
    (∀ z ∈ tunedTips P, z ≠ P.point →
      PostcriticallyFinite z ∧ NoReturn z ∧ ∀ n : ℕ, ¬ Parabolic n z) ∧
    (∀ E ⊆ attachmentTips, IsConnected (mandelbrotSet \ E)) ∧
    (∀ x ∈ mandelbrotSet, x ∉ P.locus →
      ∃ r ∈ tunedTips P, ∃ B, RationalWall r B ∧ CutsOff P.locus r B x) := by
  refine ⟨tuned_tips_countable P,tunedTips_subset P,tunedTips_root P,P.parabolic,
    fun _ hz hn => tunedTips_class P hz hn,fun _ he => punctures_connected he,?_⟩
  intro x hx hn
  have hp : P ≠ cusp := by rintro rfl; rw [cusp_locus] at hn; exact hn hx
  obtain ⟨d,⟨hd,he,_⟩,_⟩ := decoration_component P hx hn
  have hr := (tunedTips_iff P d).mpr hd
  obtain ⟨B,hb,hs⟩ := attachment_wall hp hr
  exact ⟨_,hr,_,hb,(hs x hx hn).mpr he⟩

end LeanLibrary.Schleicher
