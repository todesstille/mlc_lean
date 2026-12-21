module

public import LeanLibrary.ComplexDynamics.ExteriorPolygon.Analytic

/-! ExteriorPolygon — Visit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorPolygon

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
variable {x y t s : ℝ} {w z : ℂ} {n m : ℕ} {k : ℤ}

open LeanLibrary.SquaringPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
variable {c e u v : ℂ} {G : ℂ → ℂ}

def side (G : ℂ → ℂ) := point G '' {z | 0 < z.re ∧ inside z}

def cell (G : ℂ → ℂ) := point G '' polygon

def obstructions (G : ℂ → ℂ) := point G '' {z | 0 < z.re ∧ seam z}

theorem point_side (h : ExteriorChart c G) (hz : 0 < z.re) :
    point G z ∈ side G ↔ inside z := by
  refine ⟨?_,fun hi => ⟨z,⟨hz,hi⟩,rfl⟩⟩
  rintro ⟨w,⟨hw,hi⟩,he⟩
  obtain ⟨he₁,he₂⟩ := (point_equal h hw hz).mp he
  unfold inside at *
  rwa [← he₁,← he₂]

theorem point_cell (h : ExteriorChart c G) (hz : 0 < z.re) :
    point G z ∈ cell G ↔ fold z ∈ polygon := by
  refine ⟨?_,fun h' => ⟨fold z,h',point_fold G z⟩⟩
  rintro ⟨w,hw,he⟩
  obtain ⟨he₁,he₂⟩ := (point_equal h hw.1 hz).mp he
  have hh : fold z = fold w := by simp only [fold,he₁,he₂]
  rwa [hh,fold_self hw]

theorem visit_side (h : ExteriorChart c G) (hu : u ∈ cell G) :
    u ∈ side G ∧ quadraticMap c u ∉ side G := by
  obtain ⟨z,hz,rfl⟩ := hu
  obtain ⟨hp,hi,ho⟩ := visit.mp (show fold z ∈ polygon by rwa [fold_self hz])
  refine ⟨(point_side h hp).mpr hi,?_⟩
  have he := iterate h hp 1
  simp only [advance,pow_one,iterate_one] at he
  rw [he,point_side h (by rw [two_mul,add_re];linarith)]
  exact fun hi' => inside_not_out hi' ho

theorem side_backward (h : ExteriorChart c G) (hu : quadraticMap c u ∈ side G) :
    u ∈ side G := by
  have ho : quadraticMap c u ∈ outside c := by
    obtain ⟨w,hw,he⟩ := hu
    exact he ▸ exterior h hw.1
  have hw : u ∈ outside c := by
    rw [outside_iff] at ho ⊢
    exact fun hh => ho ((filled_iter_iff c u 1).mpr hh)
  obtain ⟨z,hz,rfl⟩ := cover h hw
  have he := iterate h hz 1
  simp only [advance,pow_one,iterate_one] at he
  rw [he,point_side h (by rw [two_mul,add_re];linarith)] at hu
  exact (point_side h hz).mpr (inside_back hu)

theorem side_iterate (h : ExteriorChart c G) (hu : (quadraticMap c)^[n] u ∈ side G)
    (hm : m ≤ n) : (quadraticMap c)^[m] u ∈ side G := by
  induction n,hm using Nat.le_induction with
  | base => exact hu
  | succ n _ ih =>
    rw [iterate_succ_apply'] at hu
    exact ih (side_backward h hu)

theorem unique_time (h : ExteriorChart c G) (hu : (quadraticMap c)^[m] u ∈ cell G)
    (hv : (quadraticMap c)^[n] u ∈ cell G) : m = n := by
  obtain ⟨hm,hm'⟩ := visit_side h hu
  obtain ⟨hn,hn'⟩ := visit_side h hv
  rw [← iterate_succ_apply' (quadraticMap c)] at hm' hn'
  exact le_antisymm (le_of_not_gt (fun hl => hn' (side_iterate h hm hl)))
    (le_of_not_gt (fun hl => hm' (side_iterate h hn hl)))

end LeanLibrary.ExteriorPolygon
