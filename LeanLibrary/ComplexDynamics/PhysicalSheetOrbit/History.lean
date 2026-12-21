module

public import LeanLibrary.ComplexDynamics.PhysicalSheetOrbit.Data

/-! PhysicalSheetOrbit — History. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSheetOrbit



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

open LeanLibrary.SheetProfiles

open LeanLibrary.PhysicalInversion LeanLibrary.KoenigsGerms LeanLibrary.StabilizedBranches
open LeanLibrary.LiftDifferentials LeanLibrary.ExteriorPiece

variable (R : TraceData c e p M V)

theorem prior_apply (d : 𝓕) (n k : ℕ) (s : ℝ) (ht : 0 < t) :
    (quadraticMap c)^[(R.m+1)*n] (prior R d (n+k) s t) = prior R d k s t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,iterate_add_apply,Nat.succ_add,prior_step R d _ s ht,ih]

theorem model_pos (d : 𝓕) (hs : s ∈ Icc R.a R.b) (ht : 0 < t) :
    0 < (model R d s t).re := SheetProfiles.pos R.A R.data R.log R.base d hs ht

/-- At every sufficiently early return the physical representative is
exactly on the ray with the encoded inverse address. -/
theorem follow (d : 𝓕) (hs : s ∈ Icc R.a R.b) (ht : 0 < t) :
    ∀ᶠ l : ℕ in atTop, representative R.P R.v l (entry R d s t) =
      prior R d (level d l) s t := by
  have he := representatives R.linear R.A.linear R.match_pt R.lift rfl
    (R.A.map d (model R d s t))
  have hg := SheetAddresses.realized R.A d (model_pos R d hs ht)
  have hh := (level_large d R.A.positive).eventually
    (SheetProfiles.trace R.A R.data R.log R.base ht)
  filter_upwards [he,hg,hh] with l hl hl' hq
  rw [entry,hl,hl']
  change R.H.symm (point (seriesAt e) (back (word R.A d (level d l))
    (view R.A R.L R.a R.b R.m R.q d s t))) = _
  rw [hq d s hs t ⟨ht,le_rfl⟩,Homeomorph.symm_apply_apply]
  rfl

theorem hits (d : 𝓕) (hs : s ∈ Icc R.a R.b) (ht : 0 < t) :
    Hits c ((R.m+1)*p) R.P R.v (entry R d s t) ((R.m+1)*d.val.1)
      (PhysicalRayClocks.ray c s t) := by
  unfold Hits
  filter_upwards [follow R d hs ht] with l hl
  have he := prior_apply R d (level d l) 0 s ht
  rw [add_zero,prior_zero] at he
  rw [hl,show (R.m+1)*d.val.1+l*((R.m+1)*p) = (R.m+1)*level d l by unfold level;ring,he]

end LeanLibrary.PhysicalSheetOrbit
