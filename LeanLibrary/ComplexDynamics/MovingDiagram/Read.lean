module

public import LeanLibrary.ComplexDynamics.MovingDiagram.Transfer

/-! Univalent re-entry converts physical sections into the compact part of a return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingDiagram

open LeanLibrary.ParabolicReturn LeanLibrary.PerturbedAtlas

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

open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.CompactDiagram LeanLibrary.RepellingFatou
open LeanLibrary.FixedPointSplitting LeanLibrary.QuantitativeInverse
open LeanLibrary.SourceMotion LeanLibrary.AnalyticMotion
variable {Z : ℂ → ℂ} {M F U : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ} {B : ℕ → ℝ}
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

open LeanLibrary.LogarithmicRotation

def read (Z : ℂ → ℂ) (b : ℝ) := invFunOn Z (OrbitComparison.band b)

theorem read_data {a : ℂ} (d : NormalizedTransit.Normalized f a b Z)
    (hx : x ∈ Z '' innerBand b) :
    AnalyticAt ℂ (read Z b) x ∧ read Z b x ∈ innerBand b ∧ Z (read Z b x) = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hh : ∀ᶠ w in 𝓝 z, w ∈ OrbitComparison.band b := by
    have hl := continuous_re.continuousAt.eventually (le_mem_nhds (by linarith [hz.1] : 1 < z.re))
    have hr := continuous_re.continuousAt.eventually (ge_mem_nhds (by linarith [hz.2] : z.re < b))
    exact (hl.and hr).mono (fun _ hw => ⟨hw.1,hw.2⟩)
  have he : read Z b ∘ Z =ᶠ[𝓝 z] id :=
    hh.mono (fun _ hw => d.univalent.leftInvOn_invFunOn hw)
  have hy : read Z b (Z z) = z := he.self_of_nhds
  have hb := PerturbedAtlas.inside hz
  exact ⟨(analyticAt_comp_iff_of_deriv_ne_zero (d.analytic _ hb) (d.regular z hb)).mp
    (analyticAt_id.congr he.symm),hy.symm ▸ hz,congrArg Z hy⟩

theorem enter {a : ℂ} (d : NormalizedTransit.Normalized f a b Z)
    (h : Sections (twist f (turn a)) S Z s H n P)
    (he : points s H P ⊆ Z '' innerBand b) :
    CompactPart f S a s Z b H n (fun i => read Z b ∘ P i) := by
  have hm {i : Label} {w : ℂ} (hw : w ∈ bounded s H i) :=
    read_data d (he (CompactDiagram.point_mem hw))
  have ht {i : Label} {w : ℂ} (hw : w ∈ bounded s H i) :=
    PerturbedAtlas.inside (hm hw).2.1
  refine ⟨⟨fun _ _ hw => (hm hw).2.1,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i w hw
    rw [comp_apply,(hm hw).2.2]
    exact (h.path _ _ hw).endpoint
  · intro i w hw
    exact (hm hw).1.continuousAt.comp_continuousWithinAt (f := P i) (h.continuous i w hw)
  · intro i w hw h₁ h₂
    exact (hm hw).1.comp_analyticWithinAt (f := P i) (h.analytic i w hw h₁ h₂)
  · intro i k w hw hv
    rw [comp_apply,comp_apply,← d.univalent.eq_iff (ht hw) (ht hv),(hm hw).2.2,(hm hv).2.2]
    exact h.same _ _ _ hw hv
  · intro i k w hw hv
    rw [comp_apply,comp_apply,← d.abel _ (ht hw) _ (ht hv),(hm hw).2.2,(hm hv).2.2]
    exact h.across _ _ _ hw hv
  · intro w hw hh
    simp only [comp_apply,(hm hw).2.2]
    exact ⟨(h.path _ _ hw).endpoint,h.overlap w hw hh⟩
  intro i w hw
  rw [comp_apply,(hm hw).2.2]
  exact h.path i w hw

end LeanLibrary.MovingDiagram
