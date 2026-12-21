module

public import LeanLibrary.ComplexDynamics.ConicalTravel.Forward

/-! ConicalTravel — Depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalTravel
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

theorem shorten (hp : Input h a) (ht : Trip h a n x y) (hd : Depth h a (m+n) y) :
    Depth h a m x := by
  obtain ⟨⟨z,hz⟩,⟨u,hu⟩⟩ := hd
  exact ⟨⟨_,hz.cancel ht hp⟩,⟨_,((ht.join hu).cut (by omega : m ≤ n+(m+n))).1⟩⟩

def height (D R : ℝ) (J : ℕ) := cutoff + 32*(D+R+J+10)

theorem at_height (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a)
    (d : Transport h Z a t (LiftPassage.projected h a W N) U N (J+1) B ε)
    (ht : ‖t‖ ≤ 2*(J:ℝ)+1) (hw : w ∈ band B) (hx : w.re ≤ 4)
    (hh : height D R J + 32*m ≤ |w.im|) : Depth h a m (U w) := by
  have hr := p.range
  unfold height cutoff at hh
  have hf : cutoff ≤ |w.im| := by
    unfold cutoff
    linarith [hr.large,hr.offset,Nat.cast_nonneg (α := ℝ) J,Nat.cast_nonneg (α := ℝ) m]
  have hb := far_small d hw (.inr hf)
  rw [add_comm w t] at hb
  apply shorten p.control.input hb
  rw [← Nat.add_assoc]
  exact depth p hv (far_room p hn (d.inside _ hw) hx ht (by linarith))

end LeanLibrary.ConicalTravel
