module

public import LeanLibrary.ComplexDynamics.CircularCuts.Defs

public section

namespace LeanLibrary.CircularCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea

theorem ordered_arc {u z w : ℂ} {t : ℝ} (ht : 0 < t)
    (hz : z ∈ capArc u t) (hw : w ∈ capArc u t) :
    ∃ a b : ℝ, a ≤ b ∧ MapsTo (circleMap u t) (Icc a b) (capArc u t) ∧
      ((circleMap u t a = z ∧ circleMap u t b = w) ∨ (circleMap u t a = w ∧ circleMap u t b = z)) := by
  -- BEGIN PROOF
  let α := ((0 : ℂ) - u).arg
  obtain ⟨s, hs, hsz⟩ := TauCeti.exists_mem_Icc_circleMap_eq α hz.2
  obtain ⟨v, hv, hvw⟩ := TauCeti.exists_mem_Icc_circleMap_eq α hw.2
  have hmaps {a b : ℝ} (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi)
      (ha' : circleMap u t (α + a) ∈ unitBall) (hb' : circleMap u t (α + b) ∈ unitBall) :
      MapsTo (circleMap u t) (Icc (α + a) (α + b)) (capArc u t) := by
    intro θ hθ
    have hlow : -Real.pi ≤ α + a - α := by linarith [ha.1]
    have hhigh : α + b - α ≤ Real.pi := by linarith [hb.2]
    exact ⟨TauCeti.circleMap_mem_ball_of_mem_Icc ht.le hlow hhigh hθ ha' hb',
      circleMap_mem_sphere u ht.le θ⟩
  have hsz' : circleMap u t (α + s) ∈ unitBall := hsz.symm ▸ hz.1
  have hvw' : circleMap u t (α + v) ∈ unitBall := hvw.symm ▸ hw.1
  rcases le_total s v with h | h
  · exact ⟨α + s, α + v, add_le_add_right h α, hmaps hs hv hsz' hvw', Or.inl ⟨hsz, hvw⟩⟩
  · exact ⟨α + v, α + s, add_le_add_right h α, hmaps hv hs hvw' hsz', Or.inr ⟨hvw, hsz⟩⟩
  -- END PROOF

end LeanLibrary.CircularCuts
