module

public import LeanLibrary.ComplexDynamics.SheetProfiles.Decode

/-! SheetProfiles — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetProfiles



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
variable {q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D W : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

open LeanLibrary.DeepRayWindows

open LeanLibrary.ClosedWindowDigits

open LeanLibrary.RescaledWindows LeanLibrary.BinarySheetShift LeanLibrary.SheetAddresses
open LeanLibrary.ExteriorSheets LeanLibrary.PeriodExtension LeanLibrary.HalfPlaneSheets
variable {p : ℕ} {M : ℂ} {V : ℂ → ℂ}
local notation "𝓐" => Atlas e p M V (seriesAt e)
local notation "𝓕" => Family e p M V (seriesAt e)

theorem full_turn (z : ℂ) (q : ℤ) : wire (z - q*I) = wire z := by
  rw [wire_equal]
  simp [Int.fract_sub_intCast]

variable (A : Atlas e p M V (seriesAt e)) (h : Data c e a b m x y r U D W H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) q)

include h hl hb

/-- Exact compatibility with the first backward digit, including both endpoints. -/
theorem match_step (d : 𝓕) (hs : s ∈ Icc a b) (ht : 0 < t) :
    halve (bit A d) (view A L a b m q d s t) =
      view A L a b m q (BinarySheetShift.up A d)
        (pullAngle a b m (bit A d) s) (shoulderLevel (m+1)*t) := by
  have hp := mul_pos (shoulder_pos (m+1)) ht
  obtain ⟨n,hn,hn'⟩ := (((tendsto_add_atTop_nat 1).eventually (fixed A h hl hb ht)).and
    (fixed A h hl hb hp)).exists
  rw [hn _ s hs t ⟨ht,le_rfl⟩,hn' _ _ (pull_maps h.wake _ hs) _ ⟨hp,le_rfl⟩]
  exact profile_step ..

/-- Through the original hybrid, the stable profile traces the
genuine physical point at every sufficiently deep inverse address. -/
theorem trace (hB : 0 < B) :
    ∀ᶠ n in atTop, ∀ (d : 𝓕), ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B,
      point (seriesAt e) (back (word A d n) (view A L a b m q d s t)) =
        H (ray c (pullWord a b m (word A d n) s) (shoulderLevel (m+1)^n*t)) := by
  filter_upwards [fixed A h hl hb hB] with n hn
  intro d s hs t ht
  have hp := mul_pos (pow_pos (shoulder_pos (m+1)) n) ht.1
  rw [hn d s hs t ht,decode,point,full_turn,value,h.image hl hp]
  exact (ExternalCoordinate.inverse_on (chosen_chart h.target)).2 (h.exterior hp _)

end LeanLibrary.SheetProfiles
