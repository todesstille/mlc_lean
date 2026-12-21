module

public import LeanLibrary.ComplexDynamics.Schleicher.InverseSector

/-! The inverse sector adjacent to the fixed external ray. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.WakePeriods LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root
open LeanLibrary.OrbitCut LeanLibrary.SectorCoordinates LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TowerCriticalVisits LeanLibrary.ExteriorSector
open LeanLibrary.OrientedSectors LeanLibrary.PeriodicDirections LeanLibrary.SectorFrontier
open LeanLibrary.SectorDoubling LeanLibrary.SectorCuts LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayComplement LeanLibrary.ClosedRay LeanLibrary.CriticalCut

variable {x y z r : ℂ} {B : Set ℂ}
variable {α β : ℝ} {a c w : ℂ} {m : ℕ}
variable {t s A l : ℝ} {g : ℂ → ℂ}
variable {j : ℕ} {e f : ℝ}

/-- The gap has a specified dyadic grid lift. Its penultimate
directions fix which sheet pulls back the complementary sector at zero. -/
structure GridGap (α β : ℝ) (m : ℕ) (w : ℂ) (e f : ℝ) : Prop where
  wake : WakeData α β m w
  low : 0 < e
  order : e < f
  high : f < 1
  left : direction e = direction α
  right : direction f = direction β
  priorLeft : squareIter m (direction e) = direction ((e-1)/2)
  priorRight : squareIter m (direction f) = direction (f/2)

def priorVertex (α : ℝ) (m : ℕ) (c : ℂ) := -orbitPoint c (wakeMark α c) m

def zeroSector (e f : ℝ) (c y : ℂ) :=
  raySector (seriesAt c) y (direction ((f-1)/2)) (direction (e/2))

private theorem zero_ray {l r : ℝ} (h : LandingPair c g x (direction l) (direction r))
    (hl : l < 0) (hr : 0 < r) (ht : r < l+1) (hs : 0 < s) :
    dynRay g 1 s ∈ raySector g x (direction l) (direction r) := by
  simpa only [show direction 0 = 1 by simp [direction]] using between_rays h hl hr ht hs

theorem grid_sheet (h : GridGap α β m w e f) (hc : c ∈ mandelbrotSet)
    (ho : c ∈ openWake α β w) :
    LandingPair c (seriesAt c) (wakeMark α c) (direction e) (direction f) ∧
    LandingPair c (seriesAt c) (priorVertex α m c) (direction ((f-1)/2)) (direction (e/2)) ∧
    priorVertex α m c ≠ wakeMark α c ∧
    ConformalStep c (zeroSector e f c (priorVertex α m c))
      (oppositeSector (seriesAt c) (wakeMark α c) e f) := by
  obtain ⟨_,_,G⟩ := return_at_mark h.wake hc ho
  have ha : -direction (angleAfter m α) = direction (e/2) := by
    rw [angle_power,← h.left,h.priorLeft,← DistinctLandingDensity.half_turn]
    ring_nf
  have hb : -direction (angleAfter m β) = direction ((f-1)/2) := by
    rw [angle_power,← h.right,h.priorRight,← DistinctLandingDensity.half_turn,
        show f/2+1/2 = (f-1)/2+1 by ring]
    simpa using direction_periodic ((f-1)/2) 1
  refine ⟨by rw [h.left,h.right]; exact G.gap.landing,?_,?_,?_⟩
  · rw [← hb,← ha]
    exact antipodal_pair (reverse_data (orbit_pair G.gap m))
  · intro hn
    have hh : quadraticMap c (wakeMark α c) = wakeMark α c := by
      conv_lhs => rw [← hn]
      simpa only [priorVertex,quadraticMap_def,neg_sq] using return_tip G.gap
    have he : orbitPoint c (wakeMark α c) m = wakeMark α c := IsFixedPt.iterate hh m
    unfold priorVertex at hn
    rw [he] at hn
    exact G.gap.landing.nonzero (neg_eq_self.mp hn)
  · unfold zeroSector oppositeSector
    rw [← hb,← ha,h.left,h.right]
    exact (cut_sheets G.gap).2.1

/-- Separation from the entire original cut, including its tip. -/
theorem grid_nesting (h : GridGap α β m w e f) (hc : c ∈ mandelbrotSet)
    (ho : c ∈ openWake α β w) :
    closure (zeroSector e f c (priorVertex α m c)) ⊆
      oppositeSector (seriesAt c) (wakeMark α c) e f := by
  obtain ⟨A,B,hn,_⟩ := grid_sheet h hc ho
  have he := h.low
  have hef := h.order
  have hf := h.high
  have hd := direction_width hef (by linarith)
  have hk := direction_width (show (f-1)/2 < e/2 by linarith) (by linarith)
  let W := zeroSector e f c (priorVertex α m c)
  let Z := raySector (seriesAt c) (priorVertex α m c) (direction (e/2)) (direction ((f-1)/2))
  have hz : closure W = Zᶜ := sector_closed_side B hk
  have htip : wakeMark α c ∈ Z := by
    have hh : wakeMark α c ∈ closure Z := by
      apply mem_closure_of_tendsto A.left.landing
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact beyond_rays B (by linarith) (by linarith) (by linarith) hs
    exact (filled_sector_closure (reverse_data B) (end_inside A.left) hh).resolve_left hn.symm
  have hi : closure W ⊆ offPair (seriesAt c) (direction f) (direction e) (wakeMark α c) := by
    intro z hz'
    rw [hz] at hz'
    by_contra hnot
    have hb : z ∈ (offPair (seriesAt c) (direction f) (direction e) (wakeMark α c))ᶜ := hnot
    rw [trace_pair (reverse_data A)] at hb
    rcases hb with rfl | (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact hz' htip
    · exact hz' (beyond_rays B (by linarith) (by linarith) (by linarith) ht)
    · exact hz' (beyond_rays B (by linarith) (by linarith) (by linarith) ht)
  apply sector_containment (reverse_data A) (width_reverse hd)
    (sector_domain B hk).1.isPreconnected.closure hi
  refine ⟨dynRay (seriesAt c) 1 1,subset_closure (zero_ray B (by linarith) (by linarith)
    (by linarith) one_pos),?_⟩
  have hh := beyond_rays A hef hf (by linarith) one_pos
  rwa [show direction 1 = 1 by simpa [direction] using direction_periodic 0 1] at hh

theorem grid_trapping (h : GridGap α β m w e f) (hc : c ∈ mandelbrotSet)
    (ho : c ∈ openWake α β w) (hz : ∀ i : ℕ, (quadraticMap c)^[i] z ∈
      filled c ∩ zeroSector e f c (priorVertex α m c)) : quadraticMap c z = z := by
  obtain ⟨A,B,_,hs⟩ := grid_sheet h hc ho
  have hi := grid_nesting h hc ho
  have he := h.low
  have hef := h.order
  have hf := h.high
  have hd := direction_width hef (by linarith)
  have hw : (oppositeSector (seriesAt c) (wakeMark α c) e f \ filled c).Nonempty := by
    have hu := angular_image B (by linarith)
      (mem_image_of_mem _ (show ((0,1) : ℝ × ℝ) ∈ openStrip ((f-1)/2) (e/2) from
        ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,one_pos⟩))
    exact ⟨_,hi (subset_closure hu.1),outside_iff.mp hu.2⟩
  obtain ⟨p,hp⟩ := inverse_trapping hs (subset_closure.trans hi)
    (sector_domain (reverse_data A) (width_reverse hd)).1.isPreconnected hw
  have hh := hp ((filled_compact c).inter_right isClosed_closure) (inter_subset_right.trans hi)
  have hq (j : ℕ) := And.intro (And.intro (hz j).1 (subset_closure (hz j).2)) (hz j).2
  exact (hh (quadraticMap c z) (fun j => hq (j+1))).trans (hh z hq).symm

end LeanLibrary.Schleicher
