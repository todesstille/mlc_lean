module

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Normalize

/-! Physical return through every marked panel and its entire inverse tail. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable (d : Charts f S A j g G H) (hs : Sign s) {i : Label}

/-- The iterate is defined in the physical domain, with both endpoints included. -/
structure Travel (f : ℂ → ℂ) (S : Set ℂ) (m : ℕ) (x y : ℂ) : Prop where
  endpoint : f^[m] x = y
  path : ∀ k ≤ m, f^[k] x ∈ S \ {0}

theorem fixes (hf : Based f S) : f 0 = 0 := by
  rcases hf with ⟨rfl,_⟩|⟨φ,hφ,_⟩
  · simp [Qzero]
  · have hh : f (φ 0) = model 0 := hφ.equation (mem_insert _ _)
    simpa [model,hφ.normal.map_zero] using hh

theorem Travel.prepend {m : ℕ} (ht : Travel f S m x y) (hf : Based f S)
    (hz : z ∈ S) (he : f z = x) : Travel f S (m+1) z y := by
  refine ⟨by rw [iterate_succ_apply,he,ht.endpoint],?_⟩
  rintro (_|k) hk
  · refine ⟨hz,?_⟩
    change z ≠ 0
    intro h
    have hn : x ≠ 0 := (ht.path 0 (Nat.zero_le _)).2
    exact hn (by rw [← he,h,fixes hf])
  rw [iterate_succ_apply,he]
  exact ht.path k (Nat.le_of_succ_le_succ hk)

include d hs in
theorem source_steps (hw : w ∈ cell s i) :
    lift j g G H s i w ^ 2 ∈ S ∧ f (lift j g G H s i w ^ 2) ∈ S := by
  by_cases hn : w ∈ rectangle
  · rw [low_lift hn,first_step d hs i hn]
    constructor
    · cases i with
      | a => rw [block,sign_sq hs];exact d.physical_source hs 0 hn
      | b => exact d.inverse.branch.source _ (companion_in d hs hn)
      | c => rw [block,sign_sq hs];exact d.physical_source (flip hs) 0 hn
    split
    · exact (d.inverse.right _ (d.toData.band hn)).source
    · exact (d.inverse.left _ (d.toData.band hn)).source
  obtain ⟨hh,rfl⟩ := high hs hw hn
  have ht : 2 < s.re*w.im := by linarith
  have he := (enter d hs hw.1 ht).1
  have he' := d.inverse.branch.maps he
  rw [high_lift d hs hw.1 ht,CylinderEnd.entry,d.inverse.branch.equation _ he']
  exact ⟨d.inverse.branch.source _ he',d.inverse.branch.source _ he⟩

include d hs in
theorem travel (hw : w ∈ cell s i) (n : ℕ) :
    Travel f S (n+2) (g^[n] (lift j g G H s i w) ^ 2) (physical j w) := by
  have hb := d.inverse.branch.based
  induction n with
  | zero =>
    have hh := d.physical_map.small w hw.1.1
    have h : Travel f S 0 (physical j w) (physical j w) :=
      ⟨rfl,fun k hk => by
        obtain rfl := Nat.eq_zero_of_le_zero hk
        rw [iterate_zero_apply]
        exact ⟨hb.contains (mem_ball_zero_iff.mpr (by linarith [hh.2])),hh.1⟩⟩
    obtain ⟨h0,h1⟩ := source_steps d hs hw
    exact (h.prepend hb h1 (lift_time d hs hw)).prepend hb h0 rfl
  | succ n ih =>
    have hm := d.inverse.branch.maps.iterate n (lift_mem d hs hw)
    rw [iterate_succ_apply']
    exact ih.prepend hb (d.inverse.branch.source _ hm) (d.inverse.branch.equation _ hm)

end LeanLibrary.ParabolicReturn
