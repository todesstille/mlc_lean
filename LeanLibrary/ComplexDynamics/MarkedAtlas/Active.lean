module

public import LeanLibrary.ComplexDynamics.MarkedAtlas.Uniform

/-! Realizing the physical lifts for the exact normalization in the sample formula. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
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

open LeanLibrary.CylinderGerm LeanLibrary.CylinderOrbit LeanLibrary.FatouStrip

variable {φ : ℂ → ℂ}

structure Active (h : ℂ → ℂ) (S : Set ℂ) (a s : ℂ) (l : ℕ) (A : ℝ) (φ : ℂ → ℂ) : Prop where
  normal : ParabolicReturn.Normalized φ
  paths : ∃ Z, Lifts (twist h (turn a)) (source S a)
    (renorm φ (angle h a s)) (CylinderOrbit.domain φ (angle h a s)) Z A l

theorem active (hc₀ : Clear h a B U) (hf : Based h S)
    (hF : Full h (source S a) a s U B l E)
    (hφ : Rotated s (angle h a s) (projection s E) φ) :
    Active h S a s l (B-1) φ := by
  obtain ⟨G,hG⟩ := principal_exists hf
  obtain ⟨p,hB,hE,_⟩ := realize hc₀ hG
  have hu (w : ℂ) (hw : 1 ≤ w.re) : p.inv w = U w := by rw [hE,right_value hw]
  have hs := hF.sign
  refine ⟨hφ.normal,?_⟩
  rw [← hB]
  refine ⟨CylinderGerm.read p s,of_output (p := p) (φ := φ) ⟨hs,hφ.normal,hφ.jet.1,hφ.jet.2,?_⟩⟩
  intro x hx hn
  obtain ⟨i,w,hw,hc,hz,he,hx',ht⟩ := hF.resolve hφ hx hn
  obtain ⟨⟨hy,hy'⟩,hv,hv'⟩ := locate hF hB hu hw
  refine ⟨U w,⟨hv,by rw [hv'];exact hw.1⟩,?_,?_⟩
  · rw [CylinderGerm.read,hv'];exact hx'.symm
  intro u hsec hu'
  have hgerm := panel_germ hF hB hu hφ hw hc (by rwa [← he])
  refine prepend hs hsec hy ?_ ?_ ?_ ?_ ht hgerm
  · rw [hy'];exact hz.1
  · rw [CylinderGerm.read,hy',hu'];exact he.symm
  · rw [hy'];linarith [hz.2,hB]
  · rw [hy'];linarith [(before_after hF hw).2,hB]

theorem Frame.ready (d : Frame h V a U B r n H D W N t) :
    Ready h V a U B r n H := by
  obtain ⟨R,ρ,ε,K,Z,m,h₀⟩ := d
  exact ⟨D,R,ρ,ε,K,W,Z,N,m,t,h₀⟩

theorem Frame.realize (d : Frame h (source S a) a U B r n H D W N t)
    (hc : Clear h a B U) (hf : Based h S) (hm : Marked h (source S a) a s U B r n H l) :
    ∃ φ, Active h S a s l (B-1) φ ∧ Samples h a s n H D W N t φ := by
  obtain ⟨_,φ,hF,hφ,_,hd⟩ := hm _ _ _ _ d
  exact ⟨φ,active hc hf hF hφ,hd⟩

end LeanLibrary.MarkedAtlas
