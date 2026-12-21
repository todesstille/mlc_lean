module

public import LeanLibrary.ComplexDynamics.Surgery.Model
import TauCeti.Topology.Algebra.Module.Determinant

/-! Gluing along exterior charts. The two definitions coincide on an open overlap. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

variable {G : ℂ → ℂ} {c : ℂ}

/-- X and Y uniformize the complements of a compact pullback A and a
larger compact set B. The transition lies strictly inside the given domain. -/
structure Frame (X : Exterior A) (B D : Set ℂ) (t : ℝ) : Prop where
  inside : tube X t ⊆ D
  target : tube X t ⊆ B
  gap : ∀ z ∈ Bᶜ, ‖X.coord z‖ < t

open Classical in
def glue (X : Exterior A) (Y : Exterior B) (f G : ℂ → ℂ) (z : ℂ) :=
  if z ∈ A then f z else Y.point (G (X.coord z))

theorem glue_outer (X : Exterior A) (Y : Exterior B) (f G : ℂ → ℂ) (hz : z ∈ Aᶜ) :
    glue X Y f G =ᶠ[𝓝 z] Y.point ∘ G ∘ X.coord :=
  (X.compact.isClosed.isOpen_compl.eventually_mem hz).mono fun _ h => ite_eq_right h

theorem Model.agrees_on (m : Model X Y f d t s G c) :
    EqOn f (glue X Y f G) (tube X s) := by
  intro z hz
  by_cases hn : z ∈ A
  · simp [glue,hn]
  have hw := m.agrees (X.coord z) ⟨hz hn,disk_lt (X.back hn).1⟩
  rw [(X.back hn).2] at hw
  exact hw.trans (glue_outer X Y f G hn).eq_of_nhds.symm

theorem Frame.exterior (e : Frame X B D t) : Bᶜ ⊆ Aᶜ :=
  compl_subset_compl.mpr ((mem_tube X t).trans e.target)

theorem Frame.shrink (e : Frame X B D t) (h : t ≤ s) : tube X s ⊆ D :=
  fun _ hz => e.inside fun hn => h.trans_lt (hz hn)

theorem Model.escapes (m : Model X Y f d t s G c) (e : Frame X B D t) :
    Escape f (glue X Y f G) (tube X s) Bᶜ := by
  have stable : MapsTo (glue X Y f G) Bᶜ Bᶜ := by
    intro z hz
    rw [(glue_outer X Y f G (e.exterior hz)).eq_of_nhds]
    exact (Y.out (m.maps (X.back (e.exterior hz)).1)).1
  refine ⟨open_tube X m.below,Y.compact.isBounded.subset
    (fun z hz => e.target fun hn => m.lt.trans (hz hn)),m.agrees_on,
    by simpa using Y.compact.isBounded,?_,stable,?_⟩
  · intro z hz
    have hn : z ∈ Aᶜ := fun h => hz (mem_tube X s h)
    rw [(glue_outer X Y f G hn).eq_of_nhds]
    exact (Y.out (m.maps (X.back hn).1)).1
  · intro z hz
    refine LeanLibrary.Surgery.escapes X e.exterior stable (fun w hw => ?_) hz
    rw [(glue_outer X Y f G (e.exterior hw)).eq_of_nhds]
    exact m.contraction _ (X.back (e.exterior hw)).1 (e.gap _ hw)

theorem Model.smooth_glue (m : Model X Y f d t s G c) (e : Frame X B D t)
    (ho : IsOpen D) (hf : DifferentiableOn ℂ f D) : ContDiff ℝ 1 (glue X Y f G) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ A
  · have hx := mem_tube X s hz
    exact ((hf.analyticOnNhd ho z (e.shrink m.lt.le hx)).contDiffAt.restrict_scalars ℝ
      ).congr_of_eventuallyEq (m.agrees_on.symm.eventuallyEq_of_mem
        ((open_tube X m.below).mem_nhds hx))
  · have hw := (X.back hz).1
    have hX : ContDiffAt ℝ 1 X.coord z := (X.coordA z hz).contDiffAt.restrict_scalars ℝ
    have hY : ContDiffAt ℝ 1 Y.point (G (X.coord z)) :=
      (Y.pointA _ (m.maps hw)).contDiffAt.restrict_scalars ℝ
    exact (hY.comp z ((m.smooth _ hw).comp z hX)).congr_of_eventuallyEq (glue_outer X Y f G hz)

theorem Model.positive_glue (m : Model X Y f d t s G c) (hz : z ∈ Aᶜ) :
    0 < (fderiv ℝ (glue X Y f G) z).det := by
  have hw := (X.back hz).1
  have hx := (X.coordA z hz).differentiableAt
  have hy := (Y.pointA _ (m.maps hw)).differentiableAt
  have hg := (m.smooth _ hw).differentiableAt one_ne_zero
  rw [(glue_outer X Y f G hz).fderiv_eq, fderiv_comp z (hy.restrictScalars ℝ)
    (hg.comp z (hx.restrictScalars ℝ)),fderiv_comp z hg (hx.restrictScalars ℝ),
    ContinuousLinearMap.det_comp,ContinuousLinearMap.det_comp]
  exact mul_pos (analytic_det hy (point_ne Y (m.maps hw)))
    (mul_pos (m.jacobian _ hw) (analytic_det hx (coord_ne X hz)))

theorem Model.exterior_analytic (m : Model X Y f d t s G c) (e : Frame X B D t)
    (hz : z ∈ Bᶜ) : DifferentiableAt ℂ (glue X Y f G) z := by
  have hx := e.exterior hz
  have hw := (X.back hx).1
  have he : G =ᶠ[𝓝 (X.coord z)] fun w => w^d * c :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (e.gap _ hz))).mono m.power
  have hg := (show DifferentiableAt ℂ (fun w : ℂ => w^d * c) (X.coord z)
    by fun_prop).congr_of_eventuallyEq he
  exact ((Y.pointA _ (m.maps hw)).differentiableAt.comp z
    (hg.comp z (X.coordA z hx).differentiableAt)).congr_of_eventuallyEq (glue_outer X Y f G hx)

theorem Model.leading (m : Model X Y f d t s G c) (hd : 0 < d) :
    Leading (glue X Y f G) d (Y.num 0 / ((X.num 0)^d * c)) := by
  apply exterior_leading X Y hd m.nonzero
  have ht := (X.coord_zero.mono_right nhdsWithin_le_nhds).norm
  rw [norm_zero] at ht
  filter_upwards [X.far,ht.eventually (gt_mem_nhds m.positive)] with z hz ht'
  rw [(glue_outer X Y f G hz).eq_of_nhds,comp_apply,comp_apply,m.power _ ht']

theorem Model.straighten (m : Model X Y f d t s G c) (hd : 2 ≤ d) (e : Frame X B D t)
    (ho : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : Polynomial ℂ) (k : ℝ≥0), k < 1 ∧
      Integrated (glue X Y f G) (first (glue X Y f G)) (second (glue X Y f G)) d
        (Y.num 0 / ((X.num 0)^d * c)) k H P ∧
      HybridStraightening f (staysIn f (tube X s)) P H.toOpenPartialHomeomorph := by
  refine smooth_straightening (m.escapes e) (m.smooth_glue e ho hf) (hf.mono (e.shrink m.lt.le))
    (fun _ hz => m.exterior_analytic e hz) (fun z hz => m.positive_glue ?_) (m.leading (by omega))
    hd (div_ne_zero Y.residue (mul_ne_zero (pow_ne_zero _ X.residue) m.nonzero))
  intro hn
  exact (closure_minimal (show (tube X s ∪ Bᶜ)ᶜ ⊆ (tube X s)ᶜ from
    compl_subset_compl.mpr subset_union_left) (open_tube X m.below).isClosed_compl hz) (mem_tube X s hn)

end LeanLibrary.Surgery
