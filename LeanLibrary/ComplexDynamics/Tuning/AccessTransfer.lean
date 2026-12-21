module

public import LeanLibrary.ComplexDynamics.Tuning.CantorLanding

/-! Transport of an exterior access by a straightening in the critical-value phase. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
open LeanLibrary.EdgeFibers LeanLibrary.FourRayTips LeanLibrary.FourRayReturn
open LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnLocus
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

/-- The limit uses the actual exterior path, not an arbitrary ray landing
at the same point. -/
def AccessImage (c d : ℂ) (H : ℂ ≃ₜ ℂ) (u v : ℂ) : Prop :=
  Tendsto (diskCoord (seriesAt d) ∘ H ∘ dynRay (seriesAt c) u) (𝓝[>] 0) (𝓝 v)

theorem AccessImage.unique (h : AccessImage c d H u v) (k : AccessImage c d H u w) : v = w :=
  tendsto_nhds_unique h k

theorem image_outside {F : ℂ → ℂ} (h : Straightens F (trapped c (m+1) U) d H) :
    MapsTo H (outside c) (outside d) := by
  intro a ha
  apply outside_iff.mpr
  rw [← h.filled_image]
  rintro ⟨b,hb,hb'⟩
  exact outside_iff.mp ha ((H.injective hb') ▸ hb.1)

theorem access_transfer (hc : c ∈ mandelbrotSet) (hd : LeanLibrary.RoomSeparation.RayModel d (seriesAt d))
    (h : Straightens ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hz : z ∈ trapped c (m+1) U) (hu : u ∈ allAccess (seriesAt c) z) :
    ∃ v ∈ allAccess (seriesAt d) (H z), AccessImage c d H u v := by
  have he := chosen_chart hc
  have hi : H z ∈ filled d := h.filled_image ▸ mem_image_of_mem H hz
  have hx : MapsTo (H ∘ dynRay (seriesAt c) u) (Ioi 0) (outside d) := fun _ ht =>
    image_outside h (he.bijective.mapsTo (ray_arg hu.1 ht).1)
  have hf := H.continuous.comp_continuousOn (ray_continuous_on he.toExternalSeries
    (fun _ ht => (ray_arg hu.1 ht).1))
  exact exterior_direction hd.parameter hd.trace hd.tails hd.regular hi hx hf
    ((H.continuous.tendsto z).comp hu.2)

/-- The time rescaling uses the physical period. The target power is
two, regardless of that period. -/
theorem AccessImage.step (h : AccessImage c d H u v)
    (hc : c ∈ mandelbrotSet) (hd : d ∈ mandelbrotSet)
    (hh : Straightens ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)
    (hz : z ∈ trapped c (m+1) U) (hu : u ∈ allAccess (seriesAt c) z) :
    AccessImage c d H (squareIter (m+1) u) (v^2) := by
  obtain ⟨B,hB,hi,he⟩ := hh.conjugates
  have hl : Tendsto (dynRay (seriesAt c) u) (𝓝[>] 0) (𝓝 z) := hu.2
  have hs := LeanLibrary.PrimaryRayPeriod.scale_tendsto (m+1)
  unfold AccessImage at *
  apply ((h.comp hs).pow 2).congr'
  filter_upwards [hs.eventually self_mem_nhdsWithin,
    (hl.comp hs).eventually (hB.eventually_mem (hi hz))] with t ht ht'
  have ht0 : 0 < t / 2^(m+1) := ht
  have ha : H (dynRay (seriesAt c) u (t / 2^(m+1))) ∈ outside d :=
    image_outside hh ((chosen_chart hc).bijective.mapsTo (ray_arg hu.1 ht0).1)
  simp only [comp_apply] at ht' ⊢
  rw [← coord_equation (chosen_chart hd) ha,← he _ ht',
    ray_iterate (chosen_chart hc).toExternalSeries hu.1 ht0,
    mul_div_cancel₀ _ (by positivity)]

end LeanLibrary.Tuning
