module

public import LeanLibrary.ComplexDynamics.MarkedBlock.Seam

/-! Position of the first two inverse blocks on both sheets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedBlock

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

def double (x : ℂ) := up x ∈ X ∧ -up x ∈ X

theorem on_both (h : Pulled f S y x) (hh : ‖-4/x‖ < 266) (hc : clear 27 (-4/x)) :
    double x := by
  have hp := up_pos h.negative
  have hm : up x ≠ 0 := by intro he;simp [he] at hp
  have he : project (-up x) = -4/x := by rw [project,neg_sq,up_sq]
  unfold double
  constructor
  · rw [X,mem_ofPred,up_project]
    exact ⟨hm,h.inner,hc,Or.inr ⟨hp.ne',hh⟩⟩
  · rw [X,mem_ofPred,he,neg_im]
    exact ⟨neg_ne_zero.mpr hm,h.inner,hc,Or.inr ⟨neg_ne_zero.mpr hp.ne',hh⟩⟩

theorem first_small (hz : ‖z-17‖ < 238) : ‖z‖ < 266 := by
  have he := norm_le_norm_sub_add z 17
  rw [norm_ofNat] at he;linarith

theorem second_small (hz : ‖z-7‖ < 243) : ‖z‖ < 266 := by
  have he := norm_le_norm_sub_add z 7
  rw [norm_ofNat] at he;linarith

variable (d : Data f S A j g G H)

include d in
theorem Data.principal_vertex : G (physical j 2) = criticalValue := by
  have he := d.seam AttractingSector.one_mem
  simp only [one_add_one_eq_two,d.physical_map.marked] at he
  exact he

include d in
theorem Data.vertex_iff (hw : w ∈ rectangle) : G (physical j w) = criticalValue ↔ w = 2 := by
  have hm : (2:ℂ) ∈ rectangle := by norm_num [rectangle]
  constructor
  · intro hh
    apply d.physical_map.injective hw.1 hm.1
    rw [← (d.inverse.left _ (d.band hw)).equation,hh,← d.principal_vertex]
    exact (d.inverse.left _ (d.band hm)).equation
  · rintro rfl;exact d.principal_vertex

include d in
theorem Data.other_ne (hw : w ∈ rectangle) : H (physical j w) ≠ criticalValue := by
  intro he
  have hm : (2:ℂ) ∈ rectangle := by norm_num [rectangle]
  have hh : physical j w = physical j 2 := by
    rw [← (d.inverse.right _ (d.band hw)).equation,he,← d.principal_vertex]
    exact (d.inverse.left _ (d.band hm)).equation
  rw [hh,← d.principal_vertex] at he
  have h := (d.inverse.coalesce _ (d.band hm)).mp he
  rw [← d.physical_map.marked] at h
  have he' := d.physical_map.injective hm.1 AttractingSector.one_mem h
  norm_num at he'

include d in
theorem Data.first_radius (hw : w ∈ rectangle) (hx : Pulled f S (physical j w) x) :
    ‖-4/x - 17‖ < 238 :=
  hx.first (by rw [unproject];exact d.strip.bounded _ hw.1 hw.2.1 hw.2.2)

include d in
theorem Data.locate (hw : w ∈ rectangle) (hx : Pulled f S (physical j w) x)
    (hn : x ≠ criticalValue) : double x :=
  on_both hx (first_small (d.first_radius hw hx))
    (d.first_clear hw.1 hw.2.1 hx.equation hn)

include d in
theorem Data.principal (hw : w ∈ rectangle) (hn : w ≠ 2) : double (G (physical j w)) :=
  d.locate hw (d.inverse.left _ (d.band hw)) ((d.vertex_iff hw).not.mpr hn)

include d in
theorem Data.companion (hw : w ∈ rectangle) : double (H (physical j w)) :=
  d.locate hw (d.inverse.right _ (d.band hw)) (d.other_ne hw)

include d in
theorem Data.restart (hw : w ∈ rectangle) (hx : Pulled f S (physical j w) x)
    (hy : Pulled f S x y) : double y := by
  apply on_both hy (second_small (hy.second (d.first_radius hw hx)))
  exact d.second_clear hw.1 hw.2.1 (by rw [hy.equation,hx.equation])

include d in
theorem Data.return_step (hw : w ∈ rectangle) (hu : u ∈ X) (he : u^2 = G (physical j w)) :
    Pulled f S (G (physical j w)) (g u ^ 2) ∧ double (g u ^ 2) := by
  have hh : safe (project u) := by
    rw [project,he]
    exact d.inverse.first.region _ (d.image hw.1)
  have hy := branch_pulled d.inverse.branch hu hh
  rw [he] at hy
  exact ⟨hy,d.restart hw (d.inverse.left _ (d.band hw)) hy⟩

end LeanLibrary.MarkedBlock
