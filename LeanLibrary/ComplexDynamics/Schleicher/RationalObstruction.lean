module

public import LeanLibrary.ComplexDynamics.Schleicher.NoncuspTransport

/-! The precise obstruction to periodic tests detecting a rational separator. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.WakeBoundary
open LeanLibrary.ParabolicRoots LeanLibrary.Tuning.Root LeanLibrary.SatelliteSimplicity
open LeanLibrary.RayPersistence LeanLibrary.ExternalApproximants
open LeanLibrary.HyperbolicComponents

variable {x y z r s : ℂ} {B : Set ℂ} {P : Root}

/-- Only the root can see any point outside the copy in its rational fiber. -/
theorem nonroot_fiber_in_copy (hy : y ∈ P.locus) (hn : y ≠ P.point) : fiber y ⊆ P.locus :=
  (fiber_subset_periodic (P.locus_subset hy)).trans (nonroot_periodic_in_copy hy hn)

theorem exterior_fiber_root (P : Root) (hx : x ∈ mandelbrotSet) (hn : x ∉ P.locus) :
    fiber x ∩ P.locus ⊆ {P.point} := by
  rintro y ⟨hy,hi⟩
  by_contra he
  exact hn (nonroot_fiber_in_copy hi he (fiber_symm hx hy))

/-- If a periodic fiber meets a crossing arc, it contains one of the
endpoints, even if the fiber is not known to be locally connected. -/
theorem Connector.periodic_end (h : Connector r s B) (hx : x ∈ mandelbrotSet)
    (hr : r ∈ mandelbrotSet) (hz : z ∈ periodicFiber x) (hb : z ∈ B) :
    r ∈ periodicFiber x ∨ s ∈ periodicFiber x := by
  rcases h with ⟨_,rfl⟩ | ⟨f,hf,_,h₀,h₁,hi,rfl⟩
  · exact Or.inl ((show z = r from hb) ▸ hz)
  obtain ⟨t,rfl⟩ := hb
  by_cases ht : t = 1
  · rw [ht,h₁] at hz
    exact Or.inr hz
  left
  refine ⟨hr,fun hcut => ?_⟩
  obtain ⟨Q,g,hx',hr',ho⟩ := (periodic_iff hx hr).mp hcut
  have hw := (frame g).wake
  have hpt (a : unitInterval) (ha : a < 1) : f a ∈ mandelbrotSet ∧ f a ≠ Q.point := by
    by_cases h0 : a = 0
    · rw [h0,h₀]; exact ⟨hr,hr'⟩
    have hm := hi a h0 ha.ne
    exact ⟨interior_subset hm,fun e => (root_enters_frontier Q.parabolic).2 (e ▸ hm)⟩
  have hlt : t < 1 := lt_of_le_of_ne (show t ≤ 1 from t.2.2) ht
  have he := (hpt t hlt).2
  have hs : f t ∈ connectedComponentIn (wakeBoundary (frame g).a (frame g).b Q.point)ᶜ r := by
    apply (isPreconnected_Ico.image (s := Ico (0 : unitInterval) 1) f
      hf.continuousOn).subset_connectedComponentIn ⟨0,left_mem_Ico.mpr zero_lt_one,h₀⟩ _
        (show f t ∈ f '' Ico (0 : unitInterval) 1 from ⟨t,⟨t.2.1,hlt⟩,rfl⟩)
    rintro _ ⟨a,ha,rfl⟩
    exact off_wall hw (hpt a ha.2).1 (hpt a ha.2).2
  apply hz.2
  exact (periodic_iff hx hz.1).mpr ⟨Q,g,hx',he,fun h' =>
    ho (h'.trans ((component_test hw hr hz.1 hr' he).mp hs).symm)⟩

/-- Rational accesses anywhere in a set, not just at a chosen basepoint. -/
def RationalHit (C : Set ℂ) : Prop :=
  ∃ (z : ℂ) (_ : z ∈ C) (a : ℚ), ParameterLands (direction a) z

theorem rational_obstruction (hx : x ∈ mandelbrotSet) (hy : y ∈ periodicFiber x)
    (h : Separates x y) : RationalHit (periodicFiber x) := by
  obtain ⟨B,hB,_,_,hn⟩ := h
  have hi : (periodicFiber x ∩ B).Nonempty := by
    by_contra he
    exact hn ((periodic_connected hx).isPreconnected.subset_connectedComponentIn
      (mem_periodic hx) (show periodicFiber x ⊆ Bᶜ from fun z hz h' => he ⟨z,hz,h'⟩) hy)
  obtain ⟨z,hz,hb⟩ := hi
  obtain ⟨a,b,r,s,J,_,ha,hb',hj,rfl⟩ := hB
  have hr := tip_member (direction_norm _) ha
  have ho : r ∈ periodicFiber x ∨ s ∈ periodicFiber x := by
    rcases hb with (h|h)|h
    · have he : z = r := by_contra fun h' => away_from_trace (direction_norm _) hz.1 h' h
      exact Or.inl (he ▸ hz)
    · have he : z = s := by_contra fun h' => away_from_trace (direction_norm _) hz.1 h' h
      exact Or.inr (he ▸ hz)
    exact hj.periodic_end hx hr hz h
  exact ho.elim (fun h => ⟨_,h,a,ha⟩) (fun h => ⟨_,h,b,hb'⟩)

theorem rational_eq_periodic (hx : x ∈ mandelbrotSet) (ho : ¬ RationalHit (periodicFiber x)) :
    fiber x = periodicFiber x :=
  Subset.antisymm (fiber_subset_periodic hx) fun _ hy =>
    ⟨hy.1,fun hs => ho (rational_obstruction hx hy hs)⟩

end LeanLibrary.Schleicher
