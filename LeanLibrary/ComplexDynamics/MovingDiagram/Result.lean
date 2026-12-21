module

public import LeanLibrary.ComplexDynamics.MovingDiagram.Read

/-! Compact sections for a sequence with deep re-entry. -/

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

def Reentry (f : ℂ → ℂ) (n : ℕ) (U : ℕ → ℂ → ℂ) (B : ℕ → ℝ) :=
  ∀ x, CompactDiagram.deep f n x →
    ∀ᶠ p in along x, p.2 ∈ U p.1 '' innerBand (B p.1)

theorem compact_part {a : ℕ → ℂ} {h : ℕ → ℂ → ℂ}
    (d : Diagram f S Z s H n P) (ho : SafeOverlap f s H n P)
    (u : StripSeed.Incoming f S Z (fun l => twist (h l) (turn (a l))) U B)
    (b : Family f S criticalValue (fun l => twist (h l) (turn (a l))) M T)
    (hd : ∀ᶠ l in atTop, NormalizedTransit.Normalized (h l) (a l) (B l) (U l))
    (hf : ∀ᶠ l in atTop, h l 0 = 0)
    (hr : Reentry f n U B) :
    ∀ᶠ l in atTop, ∃ E, CompactPart (h l) (T l) (a l) s (U l) (B l) H n E := by
  obtain ⟨C,hC,hp⟩ := transfer d ho u b (hf.mono (by intro l hl;simpa [twist])) (by
    filter_upwards [hd,u.grows.eventually (eventually_ge_atTop 2)] with l hl hB w hw
    exact (hl.avoids (show w ∈ OrbitComparison.band (B l) from ⟨hw.1,hw.2.trans hB⟩)).1)
  have he := compact d.valid.compact (P := fun l z => C l z ∈ U l '' innerBand (B l))
    (fun z hz => (hC z hz).limit.pair.eventually (hr z (d.location z hz)))
  filter_upwards [hd,hp,he] with l hl hp he
  refine ⟨_,enter hl hp ?_⟩
  intro z hz
  obtain ⟨i,w,hw,rfl⟩ := point_cases hz
  exact he _ (CompactDiagram.point_mem hw)

end LeanLibrary.MovingDiagram
