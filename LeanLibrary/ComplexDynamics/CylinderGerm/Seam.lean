module

public import LeanLibrary.ComplexDynamics.CylinderGerm.Read

/-! Germ continuation at all marked return representatives, including seams. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderGerm

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SectorAtlas LeanLibrary.FatouStrip LeanLibrary.PetalProjection
open LeanLibrary.TransitionGerm LeanLibrary.PeriodicLift
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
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

variable {i : Label} {φ : ℂ → ℂ}

theorem cell_accumulates (hw : w ∈ cell s i) {A : Set ℂ} (ha : A ∈ 𝓝[cell s i] w) :
    ∃ v ∈ A, v ∈ cell s i ∧ v ≠ w := by
  obtain ⟨O,ho,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ha
  obtain ⟨e,he,hb⟩ := Metric.mem_nhds_iff.mp ho
  let d := min e 1 / 4
  have hd : 0 < d := by unfold d;positivity
  have hd' : d < e := by unfold d;linarith [min_le_left e 1]
  have hd'' : d ≤ 1/4 := by unfold d;linarith [min_le_right e 1]
  have hv : (d:ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  obtain ⟨⟨hl,hu⟩,h₁,h₂⟩ := hw
  by_cases h : w.re ≤ 3/2
  · have hc : w+d ∈ cell s i := by
      refine ⟨⟨?_,?_⟩,?_,?_⟩
      · simp;linarith
      · simp;linarith
      · simpa using h₁
      · simpa using h₂
    exact ⟨w+d,hs ⟨hb (by simpa [mem_ball,dist_eq_norm,abs_of_pos hd] using hd'),hc⟩,
      hc,by simpa using hv⟩
  have hc : w-d ∈ cell s i := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simp;linarith
    · simp;linarith
    · simpa using h₁
    · simpa using h₂
  exact ⟨w-d,hs ⟨hb (by simpa [mem_ball,dist_eq_norm,abs_of_pos hd] using hd'),hc⟩,
    hc,by simpa using hv⟩

theorem image_germ {Y L F : ℂ → ℂ}
    (hw : w ∈ cell s i) (hy : ContinuousWithinAt Y (cell s i) w)
    (hi : InjOn Y (cell s i)) (hl : AnalyticAt ℂ L (Y w)) (hf : AnalyticAt ℂ F (Y w))
    (he : ∀ᶠ v in 𝓝[cell s i] w, L (Y v) = F (Y v)) :
    ∀ᶠ x in 𝓝 (Y w), L x = F x := by
  apply germ_identity hl hf
  apply frequently_iff.mpr
  intro A hA
  obtain ⟨O,ho,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨v,⟨hv,he'⟩,hv',hn⟩ := cell_accumulates hw (inter_mem (hy.preimage_mem_nhdsWithin ho) he)
  exact ⟨Y v,hsub ⟨hv,show Y v ≠ Y w from fun h => hn (hi hv' hw h)⟩,he'⟩

end LeanLibrary.CylinderGerm
