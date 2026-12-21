module

public import LeanLibrary.ComplexDynamics.ExteriorWedges.Cone

/-! ExteriorWedges — Landing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorWedges

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

open LeanLibrary.ExteriorPolygon
open LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms
variable {S : Set ℂ} {f g U V : ℂ → ℂ} {M a b : ℂ}

open LeanLibrary.NegligibleSeams

open LeanLibrary.SchlichtDiskBounds LeanLibrary.CanonicalFixedMarks
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected
variable {r δ ε : ℝ} {β : ℂ}

theorem cone_lands (h : ExteriorChart c G) (hl : Lands G 1 β) (he : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, 0 < z.re → z.re < δ → |z.im| ≤ z.re →
      dist (point G z) β < ε := by
  obtain ⟨r,hr,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hl.eventually (ball_mem_nhds β (show 0 < ε/600 by positivity)))
  change 0 < r at hr
  let δ := min (1/2) (r/(4*Real.pi))
  have hd : 0 < δ := by unfold δ;positivity
  have hh (t : ℝ) (ht : 0 < t) (ht' : t < 2*δ) :
      dist (point G t) β < ε/600 := by
    have hu : t/2 < r/(4*Real.pi) := (show t/2 < δ by linarith).trans_le (min_le_right _ _)
    have hv : 2*Real.pi*t < r := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 4*Real.pi)).mp hu]
    rw [point_ray,ofReal_re,ofReal_im,show direction 0 = 1 by simp [direction]]
    exact hw (show 2*Real.pi*t ∈ Ioo 0 r from ⟨by positivity,hv⟩)
  refine ⟨δ,hd,fun z hz hs hi => ?_⟩
  have h₁ := hh z.re hz (by linarith)
  have h₂ := hh (z.re+z.re/2) (by positivity) (by linarith)
  have hc := cone_bound h hz (hs.le.trans (min_le_left _ _)) rfl hi
  refine (dist_triangle _ (point G z.re) _).trans_lt ?_
  linarith [dist_triangle_right (point G ((z.re+z.re/2:ℝ):ℂ)) (point G z.re) β]

theorem end_lands (h : ExteriorChart c G) (hl : Lands G 1 β) (he : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ polygon, z.re < δ → dist (point G z) (-β) < ε := by
  obtain ⟨δ,hd,hz⟩ := cone_lands h hl he
  refine ⟨min δ (SquaringPolygon.height/2),lt_min hd (by unfold SquaringPolygon.height;norm_num),fun z hw hs => ?_⟩
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp hs
  have hv := hw.2.2.2.2.resolve_left ht'.not_gt
  let w := z-I/2
  have ha : w.re = z.re := by simp [w]
  have hb : |w.im| ≤ w.re := by simpa [w] using hv.le
  have hm := hz w (ha.symm ▸ hw.1) (by rwa [ha]) hb
  have hn := opposite h (z:=w) (by rw [ha];exact hw.1)
  rw [show w+I/2 = z by unfold w;abel] at hn
  rwa [hn,dist_neg_neg]

end LeanLibrary.ExteriorWedges
