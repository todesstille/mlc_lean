module

public import LeanLibrary.ComplexDynamics.Schleicher.DecorationTheorem

/-! Localization for full fibers and for subcontinua of the Mandelbrot set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.Tuning.Root

variable {x y z r : ℂ} {B : Set ℂ}
variable {P : Root} {d : ℂ}

theorem exterior_wall (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    ∃ r ∈ tunedTips P, ∃ B, RationalWall r B ∧ CutsOff P.locus r B x :=
  (decoration_theorem P).2.2.2.2.2.2 x hx hn

/-- All points of an exterior fiber that enter the copy coincide with
the actual point of attachment of the original component. -/
theorem exterior_fiber_contact (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    ∃ r ∈ tunedTips P,
      closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩ P.locus = {r} ∧
      fiber x ∩ P.locus ⊆ {r} := by
  obtain ⟨r,hr,B,hb,hs⟩ := exterior_wall P hx hn
  refine ⟨r,hr,hb.unique_contact (tunedTips_subset P hr) hx hn hs,?_⟩
  rintro y ⟨hy,hi⟩
  by_contra ht
  obtain ⟨hm,hc⟩ := hs.2 _ hi ht
  exact hy.2 ⟨B,hb.line,hs.1,hm,hc⟩

/-- No hypothesis about the other points of the periodic fiber. -/
theorem fiber_in_copy (hy : y ∈ P.locus) (ht : y ∉ tunedTips P) : fiber y ⊆ P.locus := by
  intro x hx
  by_contra hn
  obtain ⟨r,hr,_,hf⟩ := exterior_fiber_contact P hx.1 hn
  have he : y = r := hf ⟨fiber_symm (P.locus_subset hy) hx,hy⟩
  exact ht (he.symm ▸ hr)

theorem fiber_in_periodic_image (P : Root) (d : mandelbrotSet) (ht : (d:ℂ) ∉ attachmentTips) :
    fiber (P.onM d) ⊆ {z | ∃ e : mandelbrotSet, (e:ℂ) ∈ periodicFiber d ∧ (P.onM e:ℂ) = z} := by
  rw [← periodic_inter_copy]
  have hi : (P.onM d:ℂ) ∈ P.locus := by rw [← P.range_onM]; exact ⟨d,rfl⟩
  exact subset_inter (fiber_subset_periodic (P.onM d).2)
    (fiber_in_copy hi (mt (tunedTips_iff P d).mp ht))

theorem tuned_fiber_singleton (P : Root) (d : mandelbrotSet) (ht : (d:ℂ) ∉ attachmentTips)
    (hs : periodicFiber d ⊆ {(d:ℂ)}) : fiber (P.onM d) = {(P.onM d:ℂ)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_fiber (P.onM d).2))
  intro z hz
  obtain ⟨e,he,rfl⟩ := fiber_in_periodic_image P d ht hz
  rw [show e = d from Subtype.ext (hs he)]
  exact mem_singleton _

/-- Exterior members of the same full fiber have identical contacts,
even if they lie in different components off the copy. -/
theorem exterior_fiber_same_contact (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus)
    (hy : y ∈ fiber x) (hm : y ∉ P.locus) :
    closure (connectedComponentIn (mandelbrotSet \ P.locus) y) ∩ P.locus =
    closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩ P.locus := by
  obtain ⟨r,hr,B,hb,hs⟩ := exterior_wall P hx hn
  have ht := tunedTips_subset P hr
  have ho := hb.off hy.1 (show y ≠ r from fun e => hm (e.symm ▸ ht))
  have hc : y ∈ connectedComponentIn Bᶜ x := by
    by_contra he
    exact hy.2 ⟨B,hb.line,hs.1,ho,he⟩
  rw [hb.unique_contact ht hx hn hs]
  apply hb.unique_contact ht hy.1 hm
  refine ⟨ho,fun z hz hne => ?_⟩
  rw [← connectedComponentIn_eq hc]
  exact hs.2 _ hz hne

end LeanLibrary.Schleicher
