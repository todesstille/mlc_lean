module

public import LeanLibrary.ComplexDynamics.Schleicher.RationalTransfer

/-! A tuning-invariant countable union of periodic fibers containing all remaining cases. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.Tuning LeanLibrary.Tuning.Root

variable {x : ℂ}

/-- Only rational landing parameters with nontrivial periodic fiber. -/
def rationalCenters : Set ℂ :=
  {z | (∃ q : ℚ, ParameterLands (direction q) z) ∧ ¬ periodicFiber z ⊆ {z}}

theorem countable_centers : rationalCenters.Countable := by
  have hc : (⋃ q : ℚ, {z : ℂ | ParameterLands (direction q) z}).Countable := by
    refine countable_iUnion fun q => Set.Subsingleton.countable ?_
    exact fun _ ha _ hb => tendsto_nhds_unique ha hb
  apply hc.mono
  rintro z ⟨⟨q,hq⟩,_⟩
  exact mem_iUnion.mpr ⟨q,hq⟩

/-- This is a countable union of continua, not a countable set of points. -/
def rationalZone : Set ℂ := ⋃ z ∈ rationalCenters, periodicFiber z

theorem zone_iff (hx : x ∈ mandelbrotSet) :
    x ∈ rationalZone ↔ RationalHit (periodicFiber x) ∧ ¬ periodicFiber x ⊆ {x} := by
  have transfer {a b : ℂ} (ha : a ∈ mandelbrotSet) (hb : b ∈ periodicFiber a)
      (hn : ¬ periodicFiber b ⊆ {b}) : ¬ periodicFiber a ⊆ {a} := by
    intro ht
    have he : b = a := ht hb
    exact hn (he.symm ▸ ht)
  simp only [rationalZone,mem_iUnion]
  constructor
  · rintro ⟨z,⟨⟨q,hq⟩,hn⟩,hz⟩
    have hi := periodic_same_side (tip_member (direction_norm _) hq) hz
    exact ⟨⟨z,hi,q,hq⟩,transfer hx hi hn⟩
  rintro ⟨⟨z,hz,q,hq⟩,hn⟩
  have hi := periodic_same_side hx hz
  exact ⟨z,⟨⟨q,hq⟩,transfer hz.1 hi hn⟩,hi⟩

theorem tuning_zone_iff (P : Root) (d : mandelbrotSet) :
    (P.onM d:ℂ) ∈ rationalZone ↔ (d:ℂ) ∈ rationalZone := by
  rw [zone_iff (P.onM d).2,zone_iff d.2,rational_hit_iff,periodic_singleton_iff]

theorem off_zone_fiber (hx : x ∈ mandelbrotSet) (hn : x ∉ rationalZone) :
    fiber x = periodicFiber x := by
  by_cases hh : RationalHit (periodicFiber x)
  · have hs : periodicFiber x ⊆ {x} := by_contra fun he => hn ((zone_iff hx).mpr ⟨hh,he⟩)
    exact Subset.antisymm (fiber_subset_periodic hx) (hs.trans (singleton_subset_iff.mpr (mem_fiber hx)))
  exact rational_eq_periodic hx hh

/-- Exact full-fiber transport for every tuning off one fixed set.
The existence of a single rational landing at the basepoint does not
by itself exclude this theorem, as shown by the tuned dyadic tips. -/
theorem off_zone_transport (P : Root) (d : mandelbrotSet) (hn : (d:ℂ) ∉ rationalZone) :
    fiber (P.onM d) = {z | ∃ e : mandelbrotSet, (e:ℂ) ∈ fiber d ∧ (P.onM e:ℂ) = z} := by
  have hd : (d:ℂ) ≠ 1/4 := by
    intro he
    apply hn
    rw [zone_iff d.2,he,cusp_periodic_fiber]
    have hm : (1/4:ℂ) ∈ closure mainCardioid := cusp_periodic_fiber.subset (mem_periodic cusp_parameter)
    exact ⟨root_hit cusp hm,fun h => (by norm_num : (0:ℂ) ≠ 1/4) (h (subset_closure zero_mem_mainCardioid))⟩
  rw [off_zone_fiber (P.onM d).2 (mt (tuning_zone_iff P d).mp hn),
    off_zone_fiber d.2 hn,noncusp_transport P d hd]

theorem off_zone_trivial_iff (P : Root) (d : mandelbrotSet) (hn : (d:ℂ) ∉ rationalZone) :
    fiber (P.onM d) ⊆ {(P.onM d:ℂ)} ↔ fiber d ⊆ {(d:ℂ)} := by
  rw [off_zone_fiber (P.onM d).2 (mt (tuning_zone_iff P d).mp hn),
    off_zone_fiber d.2 hn,periodic_singleton_iff]

end LeanLibrary.Schleicher
