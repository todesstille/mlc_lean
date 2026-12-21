module

public import LeanLibrary.ComplexDynamics.PhysicalRayClocks.Lifts

/-! PhysicalRayClocks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalRayClocks

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {p q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D V : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

theorem left_eq (a b : ℝ) (m : ℕ) :
    pullAngle a b m false b = a + (b-a)/2^(m+1) := rfl
theorem right_eq (a b : ℝ) (m : ℕ) :
    pullAngle a b m true a = b - (b-a)/2^(m+1) := by
  simp only [pullAngle,ite_true]
  ring

theorem Data.base (h : Data c e a b m x y r U D V H)
    (hl : ChordLog (diskTransfer c e H) L) :
    ∃ p, Base L a b (shoulderLevel (m+1)) p := by
  have ha : Step L (shoulderLevel (m+1)) a a := by
    have hg : pullAngle a b m false a = a := by simp [pullAngle]
    have he := h.step (s:=a) hl false h.vertices.1 (by
      rw [hg];exact h.geometry.piece.gap.landing.left.landing)
    rwa [hg] at he
  have hb : Step L (shoulderLevel (m+1)) b b := by
    have hg : pullAngle a b m true b = b := by simp [pullAngle]
    have he := h.step (s:=b) hl true h.vertices.1 (by
      rw [hg];exact h.geometry.piece.gap.landing.right.landing)
    rwa [hg] at he
  have hs : Step L (shoulderLevel (m+1)) (child a b (shoulderLevel (m+1)) false b) b := by
    rw [child_eq]
    exact h.step hl false h.vertices.2 (by rw [left_eq];exact h.geometry.finite_block.1.landing)
  have ht : Step L (shoulderLevel (m+1)) (child a b (shoulderLevel (m+1)) true a) a := by
    rw [child_eq]
    exact h.step hl true h.vertices.2 (by rw [right_eq];exact h.geometry.finite_block.2.1.landing)
  obtain ⟨hl',hu,hr⟩ := h.frame.intervals
  have hw := h.frame.upper
  exact initial hl h.direct h.frame ha hb hs ht
    (h.opposite hl hs hb (width_distinct (direction_norm _)
      (direction_width (hu.trans hr) (by linarith))))
    (h.opposite hl ht ha (width_distinct (direction_norm _)
      (direction_width (hl'.trans hu) (by linarith))).symm)

theorem Data.exists_base (h : Data c e a b m x y r U D V H) :
    ∃ L p, ChordLog (diskTransfer c e H) L ∧ Base L a b (shoulderLevel (m+1)) p := by
  obtain ⟨L,hl⟩ := h.direct.chord_log
  obtain ⟨p,hp⟩ := h.base hl
  exact ⟨L,p,hl,hp⟩

end LeanLibrary.PhysicalRayClocks
