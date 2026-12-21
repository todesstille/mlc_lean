module

public import LeanLibrary.ComplexDynamics.BinaryRayOrder.Result

/-! Lift the actual external map of a hybrid chart at the four characteristic rays. -/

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

/-- The old hybrid chart, with no prescribed exterior correspondence. -/
structure Data (c e : ℂ) (a b : ℝ) (m : ℕ) (x y r : ℂ) (U D V : Set ℂ)
    (H : ℂ ≃ₜ ℂ) : Prop where
  source : c ∈ mandelbrotSet
  target : e ∈ mandelbrotSet
  wake : WakeData a b m r
  geometry : Geometry c a b m x y U D V
  chart : Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) e H

def ray (c : ℂ) (s t : ℝ) := point (seriesAt c) (loc t s)

theorem ray_eq (c : ℂ) (s t : ℝ) :
    ray c s t = dynRay (seriesAt c) (direction s) (2*Real.pi*t) := by
  rw [ray,point_ray,loc_re,loc_im]

theorem ray_land (hl : Lands (seriesAt c) (direction s) x) :
    Tendsto (ray c s) (𝓝[>] 0) (𝓝 x) :=
  (Tendsto.comp hl (scale (by positivity : 0 < 2*Real.pi))).congr (fun t => (ray_eq ..).symm)

theorem child_eq (a b : ℝ) (m : ℕ) (i : Bool) (s : ℝ) :
    child a b (shoulderLevel (m+1)) i s = pullAngle a b m i s := by
  simp only [child,endpoint,pullAngle,shoulderLevel,div_eq_inv_mul]

variable (h : Data c e a b m x y r U D V H)
include h

theorem Data.direct : DirectDisk (diskTransfer c e H) := by
  obtain ⟨z,hz,hz'⟩ := h.chart.topological.filled_image.symm.subset (critical_filled h.target)
  exact oriented_transfer h.source h.target h.chart.plane (image_outside h.chart.topological)
    hz.1 (hz'.symm ▸ critical_filled h.target : H z ∈ filled e)

theorem Data.frame : Frame a b (shoulderLevel (m+1)) := by
  have hh := h.geometry.piece.gap
  exact ⟨hh.lower,hh.upper,shoulder_pos _,
    (shoulder_small (wake_long h.wake)).trans_lt (by norm_num)⟩

theorem Data.exterior (ht : 0 < t) (s : ℝ) : H (ray c s t) ∈ outside e :=
  image_outside h.chart.topological (ExteriorPolygon.exterior (chosen_chart h.source)
    (by rw [loc_re];exact ht : 0 < (loc t s).re))

theorem Data.image (hl : ChordLog (diskTransfer c e H) L) (ht : 0 < t) (s : ℝ) :
    wire (rail L s t) = diskCoord (seriesAt e) (H (ray c s t)) := by
  have hp : 0 < (loc t s).re := by rw [loc_re];exact ht
  exact (lifted_eq hl h.direct hp).trans (disk_transfer_eq (wire_mem hp).2)

theorem Data.ray_action (i : Bool) (s : ℝ) (ht : 0 < t) :
    (quadraticMap c)^[m+1] (ray c (pullAngle a b m i s) (shoulderLevel (m+1)*t)) =
      ray c s t := by
  have hp := shoulder_pos (m+1)
  rw [ray_eq,ray_eq,ray_iterate (chosen_chart h.source).toExternalSeries
    (direction_norm _) (by positivity),pull_direction h.wake]
  unfold shoulderLevel
  congr 1
  field_simp

end LeanLibrary.PhysicalRayClocks
