module

public import LeanLibrary.ComplexDynamics.BaseLimit.Result

/-! A compact physical return whose loss from the end of the strip is bounded. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocatedReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

open LeanLibrary.LogarithmicRotation

def Reentry (f : ℂ → ℂ) (n : ℕ) (U : ℕ → ℂ → ℂ) (B : ℕ → ℝ) :=
  ∀ x, CompactDiagram.deep f n x →
    ∀ᶠ p in along x, p.2 ∈ U p.1 '' innerBand (B p.1)

def NearEnd (a : ℂ) (C : ℝ) (S : Label → Set ℂ) (E : Label → ℂ → ℂ) :=
  ∀ i w, w ∈ S i → a⁻¹.re-C ≤ (E i w).re

theorem finite_part {U : ℕ → ℂ → ℂ} {B : ℕ → ℝ} {a : ℕ → ℂ} {h : ℕ → ℂ → ℂ}
    (d : Diagram f S Z s H n P) (ho : SafeOverlap f s H n P)
    (u : StripSeed.Incoming f S Z (fun l => twist (h l) (turn (a l))) U B)
    (b : Family f S criticalValue (fun l => twist (h l) (turn (a l))) M T)
    (hd : ∀ᶠ l in atTop, NormalizedTransit.Normalized (h l) (a l) (B l) (U l))
    (hf : ∀ᶠ l in atTop, h l 0 = 0)
    (hr : Located f n a U B) :
    ∀ᶠ l in atTop, ∃ E, CompactPart (h l) (T l) (a l) s (U l) (B l) H n E ∧
      NearEnd (a l) (5003*(n/10)) (bounded s H) E := by
  obtain ⟨C,hC,hp⟩ := transfer d ho u b (hf.mono (by intro l hl;simpa [twist])) (by
    filter_upwards [hd,u.grows.eventually (eventually_ge_atTop 2)] with l hl hB w hw
    exact (hl.avoids (show w ∈ OrbitComparison.band (B l) from ⟨hw.1,hw.2.trans hB⟩)).1)
  have he := compact d.valid.compact (P := fun l z => C l z ∈ U l '' located (a l) (B l) (n/10))
    (fun z hz => (hC z hz).limit.pair.eventually (hr z (d.location z hz)))
  filter_upwards [hd,hp,he] with l hl hp he
  refine ⟨_,MovingDiagram.enter hl hp ?_,?_⟩
  · intro z hz
    obtain ⟨i,w,hw,rfl⟩ := point_cases hz
    exact image_mono inter_subset_left (he _ (CompactDiagram.point_mem hw))
  intro i w hw
  obtain ⟨z,hz,hz'⟩ := he _ (CompactDiagram.point_mem hw)
  change _ ≤ (MovingDiagram.read (U l) (B l) (C l (P i w))).re
  rw [← hz',MovingDiagram.read,hl.univalent.leftInvOn_invFunOn (PerturbedAtlas.inside hz.1)]
  exact hz.2

end LeanLibrary.LocatedReturn
