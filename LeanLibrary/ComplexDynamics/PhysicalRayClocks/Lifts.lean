module

public import LeanLibrary.ComplexDynamics.PhysicalRayClocks.Chart

/-! PhysicalRayClocks — Lifts. -/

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

variable (h : Data c e a b m x y r U D V H)
include h

theorem Data.vertices : x ∈ trapped c (m+1) U ∧ y ∈ trapped c (m+1) U := by
  have he := h.geometry.four_rays.2.2.2
  exact ⟨(show x ∈ frontier U ∩ trapped c (m+1) U by rw [he];simp).2,
    (show y ∈ frontier U ∩ trapped c (m+1) U by rw [he];simp).2⟩

theorem Data.double (hl : ChordLog (diskTransfer c e H) L) (i : Bool)
    (ht : 0 < t) (s : ℝ)
    (he : let w := ray c (pullAngle a b m i s) (shoulderLevel (m+1)*t)
          H ((quadraticMap c)^[m+1] w) = quadraticMap e (H w)) :
    wire (rail L (pullAngle a b m i s) (shoulderLevel (m+1)*t)) ^ 2 =
      wire (rail L s t) := by
  have hp := mul_pos (shoulder_pos (m+1)) ht
  dsimp only at he
  rw [h.ray_action i s ht] at he
  rw [h.image hl hp,h.image hl ht,← coord_equation (chosen_chart h.target) (h.exterior hp _),he]

theorem Data.step (hl : ChordLog (diskTransfer c e H) L) (i : Bool)
    (hz : z ∈ trapped c (m+1) U) (hs : Lands (seriesAt c) (direction (pullAngle a b m i s)) z) :
    Step L (shoulderLevel (m+1)) (pullAngle a b m i s) s := by
  obtain ⟨J,ho,hj,he⟩ := h.chart.topological.conjugates
  have ht := (ray_land hs).comp (scale (shoulder_pos (m+1)))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (ho.eventually_mem (hj hz))] with t hp ht'
  exact h.double hl i hp _ (he _ ht')

theorem Data.not_same (hl : ChordLog (diskTransfer c e H) L)
    (ht : 0 < t) {s u : ℝ} (hn : direction s ≠ direction u) :
    wire (rail L s t) ≠ wire (rail L u t) := by
  rw [h.image hl ht,h.image hl ht]
  intro he
  have hi := congrArg (externalPoint (seriesAt e)) he
  rw [(inverse_on (chosen_chart h.target)).2 (h.exterior ht _),
    (inverse_on (chosen_chart h.target)).2 (h.exterior ht _)] at hi
  have hp (s : ℝ) : 0 < (loc t s).re := by rw [loc_re];exact ht
  have hg := (point_equal (chosen_chart h.source) (hp s) (hp u)).mp (H.injective hi)
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp hg.2
  simp only [loc_im] at hk
  exact hn ((congrArg direction (show s = u+k by linarith)).trans
    (ExteriorSector.direction_periodic u k))

theorem Data.opposite (hl : ChordLog (diskTransfer c e H) L)
    {s u : ℝ} (hs : Step L (shoulderLevel (m+1)) s u)
    (hu : Step L (shoulderLevel (m+1)) u u) (hne : direction s ≠ direction u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), wire (rail L s t) = -wire (rail L u t) := by
  have hp := shoulder_pos (m+1)
  have he := scale (inv_pos.mpr hp)
  filter_upwards [self_mem_nhdsWithin,he.eventually hs,he.eventually hu] with t ht hs' hu'
  have hg := hs'.trans hu'.symm
  rw [mul_inv_cancel_left₀ hp.ne',sq_eq_sq_iff_eq_or_eq_neg] at hg
  exact hg.resolve_left (h.not_same hl ht hne)

end LeanLibrary.PhysicalRayClocks
