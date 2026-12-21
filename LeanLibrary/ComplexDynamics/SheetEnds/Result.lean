module

public import LeanLibrary.ComplexDynamics.SheetEnds.Continue

/-! SheetEnds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetEnds

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets

variable {W : Set ℂ} {t s : ℝ} {i : Family c p M V G}

def closeAt (D : ℂ → ℂ) (v z : ℂ) := if z = tip then v else D z

theorem on_slit (D : ℂ → ℂ) (v : ℂ) : EqOn (closeAt D v) D slit := by
  intro z hz
  have hn : z ≠ tip := by
    intro he
    have := hz.1
    rw [he] at this
    simp [tip] at this
  simp [closeAt,hn]

/-- A limit on the open polygon gives continuity on the entire
closure, including approaches along the sides. -/
theorem continuous_closure (hd : ContinuousOn D slit) {v : ℂ}
    (ht : ∀ ε > 0, ∃ t > 0, ∀ z ∈ polygon, z.re < t → dist (D z) v < ε) :
    ContinuousOn (closeAt D v) (closure polygon) := by
  have hc : ContinuousOn (closeAt D v) slit := hd.congr (on_slit _ _)
  have ho : IsOpen slit := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  intro w hw
  rcases closed_shape hw with rfl|hs
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨t,ht,he⟩ := ht (ε/2) (half_pos hε)
    refine ⟨t,ht,?_⟩
    intro x hx hxt
    rw [show closeAt D v tip = v by simp [closeAt]]
    rcases closed_shape hx with rfl|hs
    · simpa [closeAt] using hε
    rw [on_slit _ _ hs]
    have hr : x.re < t := by
      have hh := Complex.re_le_norm (x-tip)
      rw [← dist_eq_norm,sub_re,show tip.re = 0 by simp [tip],sub_zero] at hh
      exact hh.trans_lt hxt
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hc' := ((hd.continuousAt (ho.mem_nhds hs)).dist
      (continuousAt_const (y := v))).mono_left (nhdsWithin_le_nhds (s := polygon))
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply le_of_tendsto hc'
    filter_upwards [self_mem_nhdsWithin,
      (continuous_re.continuousWithinAt (s := polygon)).eventually (gt_mem_nhds hr)]
      with z hz hzt
    exact (he _ hz hzt).le
  · exact (hc.continuousAt (ho.mem_nhds hs)).continuousWithinAt

theorem closed (h : ExteriorChart c G) (hl : Lands G 1 β) (hw : -β ∈ W)
    (hB : Sheet c p M V W id i.val.1 B) (ht : 0 < t)
    (he : EqOn (branch i) (B ∘ point G) (endSet t)) :
    ContinuousOn (closeAt (branch i) (B (-β))) (closure polygon) := by
  apply continuous_closure (sheet i).analytic.continuousOn
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp
    (hB.analytic _ hw).continuousAt ε hε
  obtain ⟨δ,hd,hd'⟩ := end_lands h hl hr
  refine ⟨min t δ,lt_min ht hd,fun z hz hzt => ?_⟩
  rw [he (show z ∈ endSet t from ⟨hz,(lt_min_iff.mp hzt).1⟩)]
  exact hr' (hd' z hz (lt_min_iff.mp hzt).2)

theorem bounded (h : ExteriorChart c G) (hl : Lands G 1 β) (hw : -β ∈ W)
    (hB : Sheet c p M V W id i.val.1 B) (ht : 0 < t)
    (he : EqOn (branch i) (B ∘ point G) (endSet t)) :
    Bornology.IsBounded (domain i) := by
  have hk := (isCompact_of_isClosed_isBounded isClosed_closure bounded_polygon.closure).image_of_continuousOn
    (closed h hl hw hB ht he)
  apply hk.isBounded.subset
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,subset_closure hz,on_slit _ _ (in_slit hz)⟩

end LeanLibrary.SheetEnds
