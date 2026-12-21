module

public import LeanLibrary.ComplexDynamics.OrientedRayDisk.Reflection

/-! OrientedRayDisk — Edges. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedRayDisk

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns


open LeanLibrary.ZeroRayTurns LeanLibrary.FullCopyMarks LeanLibrary.CanonicalRays
open LeanLibrary.SatelliteTower LeanLibrary.CanonicalFixedMarks
variable {M c : ℂ} {π₀ P Q E δ : ℝ} {α : ℚ}

open LeanLibrary.FirstPhaseGeometry

open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnLocus LeanLibrary.FixedCopyStart
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.SatelliteNesting
variable {θ : ℕ → ℚ} {H : ℕ → Set ℂ} {r : ℕ → ℂ}
variable {T : ∀ i, LevelSector (chainPeriod θ) H θ r i} {j : ℕ}

open LeanLibrary.SignedPhaseGeometry

open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.BottcherUniqueness LeanLibrary.DiskRadical LeanLibrary.CharacteristicGap
open LeanLibrary.SectorFrontier LeanLibrary.ClosedReturnMap LeanLibrary.TrappedReturn
open LeanLibrary.PrimarySectorTheorem
variable {G : ℂ → ℂ} {s l : ℝ} {U : Set ℂ} {q : ℂ}

def beta (α : ℚ) (z : ℂ) := face α (1-z)
def inside (α : ℚ) (z : ℂ) (L : ℝ) :=
  face α ⁻¹' region (beta α z) (-(beta α z).im) L

theorem flip (α : ℚ) (z : ℂ) : face α z = 1-beta α z := by
  unfold beta face; split <;> simp

theorem connected (h : Geometry (beta α z) (face α c) P Q)
    (hl : 0 < L) : IsPreconnected (inside α z L) := by
  have he : inside α z L = face α '' region (beta α z) (-(beta α z).im) L := by
    ext x
    constructor
    · exact fun hx => ⟨_,hx,face_involutive α x⟩
    rintro ⟨w,hw,rfl⟩
    rw [inside,mem_preimage,face_involutive α]
    exact hw
  rw [he]
  exact (QuadrantDisks.convex h.actual.win.shape hl).isPreconnected.image _
    (face_continuous α).continuousOn

theorem no_tip (h : Geometry (beta α z) (face α c) P Q) (L : ℝ) : z ∉ inside α z L := by
  intro hz
  have hi : (face α z).im < 0 := hz.1
  rw [flip,sub_im,one_im] at hi
  exact h.actual.win.shape.pos.not_ge (by linarith)

theorem no_edge (h : Geometry (beta α z) (face α c) (m+1:ℕ) Q) (hm : 3 ≤ m+1)
    (hc : c ∈ mandelbrotSet) (hu : ‖u‖=1) (hp : u^(2^(m+1):ℕ)=u)
    (hr : Lands (seriesAt c) u z) (hs : 0 < s) : dynRay (seriesAt c) u s ∉ inside α z cut := by
  rw [inside,mem_preimage,face_ray hc hu α hs]
  have hl := face_lands hc hu α hr
  rw [flip α z] at hl
  have hd : face α u ^ (2^(m+1):ℕ) = face α u := by
    unfold face;split
    · exact hp
    rw [← map_pow,hp]
  exact h.avoids hm (face_unit α hu) hd hl hs

theorem frontier_free (h : Geometry (beta α z) (face α c) (m+1:ℕ) Q) (hm : 3 ≤ m+1)
    (k : CharacteristicGap c (seriesAt c) z x y m) :
    Disjoint (inside α z cut) (frontier (characteristicSector (seriesAt c) z x y)) := by
  have he := (sector_geometry k.landing ⟨x,y,k.lower,k.upper,rfl,rfl⟩).2.2
  rw [characteristicSector,he,disjoint_left]
  rintro w hw (rfl | (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩))
  · exact no_tip h _ hw
  · apply no_edge h hm k.landing.parameter k.landing.left.unit _ k.landing.left.landing hs hw
    rw [← direction_mul];push_cast;exact k.leftReturn
  apply no_edge h hm k.landing.parameter k.landing.right.unit _ k.landing.right.landing hs hw
  rw [← direction_mul];push_cast;exact k.rightReturn

end LeanLibrary.OrientedRayDisk
