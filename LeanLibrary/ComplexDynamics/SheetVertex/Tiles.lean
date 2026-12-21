module

public import LeanLibrary.ComplexDynamics.SheetVertex.Continue

/-! The two closed second blocks and their exact sheet identifications. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVertex

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

/-- The upper copy of each twice pulled-back block. -/
def tile (j g G : ℂ → ℂ) (s : ℂ) := CriticalPair.up ∘ next j g G s

theorem tile_sq (j g G : ℂ → ℂ) (s w : ℂ) :
    tile j g G s w ^ 2 = next j g G s w := up_sq _

theorem tile_vertex (j g G : ℂ → ℂ) (s : ℂ) :
    tile j g G s 2 = CriticalPair.up (G criticalValue) := by
  rw [tile,comp_apply,next,ite_eq_left rfl]

variable (d : Charts f S A j g G H)

include d in
theorem Charts.tile_in (hs : Sign s) (hw : w ∈ rectangle) : tile j g G s w ∈ X :=
  (d.pulled hs hw).2.1

include d in
theorem Charts.tile_pos (hs : Sign s) (hw : w ∈ rectangle) : 0 < (tile j g G s w).im :=
  up_pos (d.pulled hs hw).1.negative

include d in
theorem Charts.continuous_tile (hs : Sign s) : ContinuousOn (tile j g G s) rectangle := by
  intro w hw
  exact (up_analytic (d.pulled hs hw).1.negative).continuousAt.comp_continuousWithinAt
    (d.joined hs _ hw)

include d in
theorem Charts.sheet (hs : Sign s) (hw : w ∈ rectangle) (hn : w ≠ 2) :
    tile j g G s w = s*g (side j G s w) := by
  have hm := d.side_mem hs hw hn
  have hh : safe (project (side j G s w)) := by
    rw [project,side_sq hs]
    exact d.inverse.first.region _ (d.toData.image hw.1)
  have hp := up_pos (d.inverse.left _ (d.toData.band hw)).negative
  rw [tile,comp_apply,next,ite_eq_right hn]
  rcases hs with rfl|rfl
  · rw [one_mul]
    exact upper_step d.inverse.branch hm hh (by rw [side,one_mul];exact hp)
  · rw [neg_one_mul]
    exact lower_step d.inverse.branch hm hh (by rw [side,neg_one_mul,neg_im];exact neg_neg_of_pos hp)

include d in
theorem Charts.tile_equation (hs : Sign s) (hw : w ∈ rectangle) :
    f (tile j g G s w ^ 2) = line j G w := by
  rw [tile_sq];exact (d.pulled hs hw).1.equation

include d in
theorem Charts.tile_return (hs : Sign s) (hw : w ∈ rectangle) :
    f (f (tile j g G s w ^ 2)) = physical j w := by
  rw [d.tile_equation hs hw]
  exact (d.inverse.left _ (d.toData.band hw)).equation

include d in
theorem Charts.tiles_equal (hs : Sign s) (ht : Sign t) (hw : w ∈ rectangle) (hz : z ∈ rectangle) :
    tile j g G s w = tile j g G t z ↔ w = z ∧ (s = t ∨ w = 2) := by
  constructor
  · intro he
    have hh := d.tile_return hs hw
    rw [he,d.tile_return ht hz] at hh
    have he' := d.physical_map.injective hz.1 hw.1 hh
    subst z
    refine ⟨rfl,or_iff_not_imp_right.mpr fun hn => ?_⟩
    have hc := congrArg (fun y : ℂ => y ^ 2) he
    simp only [tile_sq,next,ite_eq_right hn] at hc
    have hd := projected_injective d.inverse.branch (d.side_mem hs hw hn) (d.side_mem ht hw hn) hc
    exact mul_right_cancel₀ (d.toData.principal hw hn).1.1 hd
  · rintro ⟨rfl,rfl|rfl⟩
    · rfl
    · rw [tile_vertex,tile_vertex]

include d in
theorem Charts.full_entry (hs : Sign s) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ rectangle, (project (g^[n] (tile j g G s w))).re < R := by
  have hk := rectangle_compact.image_of_continuousOn (d.continuous_tile hs)
  have hi : tile j g G s '' rectangle ⊆ X := by
    rintro _ ⟨w,hw,rfl⟩;exact d.tile_in hs hw
  filter_upwards [uniform_left hk hi R] with n hn
  exact fun w hw => hn d.inverse.branch _ (mem_image_of_mem _ hw)

include d in
theorem Charts.finite_time (hs : Sign s) (hw : w ∈ rectangle) (n : ℕ) :
    f^[n+2] (g^[n] (tile j g G s w) ^ 2) = physical j w := by
  rw [Nat.add_comm n,iterate_add_apply,d.inverse.branch.physical n (d.tile_in hs hw)]
  exact d.tile_return hs hw

end LeanLibrary.SheetVertex
