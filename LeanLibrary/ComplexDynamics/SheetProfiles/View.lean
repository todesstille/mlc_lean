module

public import LeanLibrary.ComplexDynamics.SheetAddresses.Result

/-! Stable physical windows attached to the actual sheets. -/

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

/-- The limit here is eventually a constant. The same choice works
simultaneously on every bounded positive height range. -/
def view (A : Atlas e p M V (seriesAt e)) (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) (q : ℤ)
    (d : 𝓕) (s t : ℝ) : ℂ :=
  limUnder atTop (fun n => profile L a b m q (word A d n) s t)

variable (A : Atlas e p M V (seriesAt e)) (h : Data c e a b m x y r U D W H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) q)

include h hl hb

theorem fixed (hB : 0 < B) :
    ∀ᶠ n in atTop, ∀ (d : 𝓕), ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B,
      view A L a b m q d s t = profile L a b m q (word A d n) s t := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (stable h hl hb hB)
  filter_upwards [eventually_ge_atTop k] with n hn
  intro d s hs t ht
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [word,hk j (hn.trans hj) _ _ s hs t ht]
    exact ih

theorem cont (d : 𝓕) (hB : 0 < B) :
    ContinuousOn (fun z : ℝ × ℝ => view A L a b m q d z.1 z.2)
      (Icc a b ×ˢ Ioc 0 B) := by
  obtain ⟨n,hn⟩ := (fixed A h hl hb hB).exists
  exact (profile_cont hl a b m q (word A d n) B).congr
    (fun z hz => hn d z.1 hz.1 z.2 hz.2)

theorem pos (d : 𝓕) (hs : s ∈ Icc a b) (ht : 0 < t) :
    0 < (view A L a b m q d s t).re := by
  obtain ⟨n,hn⟩ := (fixed A h hl hb ht).exists
  rw [hn d s hs t ⟨ht,le_rfl⟩]
  exact profile_pos h.direct hl _ _ _ _ _ _ ht

theorem bounded {R : ℝ} (hR : 0 < R) (hB : R ≤ B) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ half ∧
      ∀ d : 𝓕, ∀ s ∈ Icc a b, ∀ t ∈ Icc R B, view A L a b m q d s t ∈ K := by
  obtain ⟨K,hK,hp,hk⟩ := RescaledWindows.compact h hl hb hR hB
  obtain ⟨n,hn,hf⟩ := (hk.and (fixed A h hl hb (hR.trans_le hB))).exists
  refine ⟨K,hK,hp,fun d s hs t ht => ?_⟩
  rw [hf d s hs t ⟨hR.trans_le ht.1,ht.2⟩]
  exact hn _ s hs t ht

end LeanLibrary.SheetProfiles
