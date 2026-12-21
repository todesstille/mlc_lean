module

public import LeanLibrary.ComplexDynamics.ExteriorPolygon.Visit

/-! ExteriorPolygon — Result. -/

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

/-- Every sheet visiting the polygon is on the interior side until
the visiting time, even at points where no boundary exclusions were made. -/
theorem prior (h : ExteriorChart c G) (hu : (quadraticMap c)^[n] u ∈ cell G) (hm : m < n) :
    (quadraticMap c)^[m] u ∈ side G ∧ quadraticMap c ((quadraticMap c)^[m] u) ∈ side G := by
  have hh := (visit_side h hu).1
  exact ⟨side_iterate h hh hm.le,by rw [← iterate_succ_apply' (quadraticMap c)];exact side_iterate h hh hm⟩

theorem visit_exists (h : ExteriorChart c G) (hu : u ∈ side G)
    (hs : ∀ n : ℕ, (quadraticMap c)^[n] u ∉ obstructions G) :
    ∃! n : ℕ, (quadraticMap c)^[n] u ∈ cell G := by
  obtain ⟨z,⟨hz,hi⟩,rfl⟩ := hu
  have he (n : ℕ) : 0 < (advance n z).re := by rw [advance_re];positivity
  have hg (n : ℕ) : ¬ seam (advance n z) :=
    fun ht => hs n ⟨_,⟨he n,ht⟩,(iterate h hz n).symm⟩
  obtain ⟨n,⟨hn,_⟩,_⟩ := first_exit hz hi hg
  have ht : (quadraticMap c)^[n] (point G z) ∈ cell G := by
    rwa [iterate h hz n,point_cell h (he n)]
  exact ⟨n,ht,fun m hm => unique_time h hm ht⟩

theorem parameter_unique (h : ExteriorChart c G) (hu : u ∈ cell G) :
    ∃! z : ℂ, z ∈ polygon ∧ point G z = u := by
  obtain ⟨z,hz,rfl⟩ := hu
  exact ⟨z,⟨hz,rfl⟩,fun w hw => slit_injective h (in_slit hw.1) (in_slit hz) hw.2⟩

theorem iterate_inside (h : ExteriorChart c G) (hu : (quadraticMap c)^[n] u ∈ side G) :
    u ∈ side G := side_iterate h hu (Nat.zero_le n)

end LeanLibrary.ExteriorPolygon
