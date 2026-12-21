module

public import LeanLibrary.ComplexDynamics.SheetEnds.Terminal

/-! SheetEnds — Continue. -/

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

/-- Only the terminal component of the intersection with W is used. -/
theorem continuation (h : ExteriorChart c G) (hl : Lands G 1 β) (hc : c ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (g : Target c W id) (hw : -β ∈ W) (i : Family c p M V G)
    (hy : ∀ w ∈ W, w ≠ (quadraticMap c)^[i.val.1] u) :
    ∃ B, Sheet c p M V W id i.val.1 B ∧ ∃ t > 0, t ≤ SquaringPolygon.height/2 ∧
      MapsTo (point G) (endSet t) W ∧ EqOn (branch i) (B ∘ point G) (endSet t) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (g.domain.mem_nhds hw)
  obtain ⟨δ,hd,hs⟩ := end_lands h hl hr
  let t := min δ (SquaringPolygon.height/2)
  have ht : 0 < t := lt_min hd (by unfold SquaringPolygon.height;norm_num)
  have he : t ≤ SquaringPolygon.height/2 := min_le_right _ _
  have hx := axis_end (show t ≤ SquaringPolygon.height from
    he.trans (by unfold SquaringPolygon.height;norm_num)) (half_pos ht) (half_lt_self ht)
  have ht' : MapsTo (point G) (endSet t) W :=
    fun z hz => hr' (hs z hz.1 (lt_of_lt_of_le hz.2 (min_le_left _ _)))
  obtain ⟨B,hB,hx'⟩ := StabilizedBranches.extend g (ht' hx) hv hm hy
    ((sheet i).hit _ (in_slit hx.1))
  have hs' : endSet t ⊆ slit := fun _ hz => in_slit hz.1
  refine ⟨B,hB,t,ht,he,ht',agree (target h hc) hs' (convex_end he).isPreconnected hv hm
    ((sheet i).analytic.continuousOn.mono hs')
    (hB.analytic.continuousOn.comp ((target h hc).analytic.continuousOn.mono hs') ht')
    (fun z hz => (sheet i).hit z (hs' hz)) (fun z hz => hB.hit _ (ht' hz)) hx hx'.symm⟩

theorem on_segment (h : ExteriorChart c G) (hc : c ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hB : Sheet c p M V W id i.val.1 B)
    (ht : 0 < t) (ht' : t ≤ SquaringPolygon.height)
    (he : EqOn (branch i) (B ∘ point G) (endSet t))
    (hs : 0 < s) (hw : ∀ y : ℝ, 0 < y → y ≤ s → -point G y ∈ W) :
    branch i (s+I/2) = B (-point G s) := by
  let R : ℝ → ℂ := fun y => y+I/2
  let K := R '' Ioc 0 s
  have hh (y : ℝ) (hy : 0 < y) : (R y).re = y ∧ R y ∈ slit := by
    simp [R,slit,hy]
    norm_num
  have hk : IsPreconnected K := isPreconnected_Ioc.image R (by fun_prop)
  have hs' : K ⊆ slit := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hh y hy.1).2
  have hw' : MapsTo (point G) K W := by
    rintro _ ⟨y,hy,rfl⟩
    rw [show R y = (y:ℂ)+I/2 from rfl,opposite h (by simpa using hy.1)]
    exact hw y hy.1 hy.2
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min ht hs)
  have hdK : R d ∈ K := ⟨d,⟨hd,(lt_min_iff.mp hd').2.le⟩,rfl⟩
  have he' := agree (target h hc) hs' hk hv hm
    ((sheet i).analytic.continuousOn.mono hs') (hB.analytic.continuousOn.comp
      ((target h hc).analytic.continuousOn.mono hs') hw')
    (fun z hz => (sheet i).hit z (hs' hz)) (fun z hz => hB.hit _ (hw' hz)) hdK
    (he (axis_end ht' hd (lt_min_iff.mp hd').1))
  rw [← opposite h (by simpa using hs)]
  exact he' ⟨s,⟨hs,le_rfl⟩,rfl⟩

end LeanLibrary.SheetEnds
