module

public import LeanLibrary.ComplexDynamics.OutgoingPassage.Regular

/-! OutgoingPassage — Repeller. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
open LeanLibrary.TransportWinding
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

variable {E₀ : ℂ → ℂ}

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}

theorem Moving.abel (d : Moving F X a₀ M h U C H n)
    (b : Limit (OutletSelectionLimit.shifted a₀ X) g C) (hg : Chart g C)
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes F a₀) z (h z))
    (hw : w ∈ outlet C) (hv : w+1 ∈ outlet C) :
    h (g w) = g (w+1) := by
  have ht := hp _ (mem_ball_zero_iff.mpr ((d.omits b hg hw).2.trans_lt (by norm_num)))
  obtain ⟨j,hj,_⟩ := slice_room hw
  obtain ⟨k,hk,_⟩ := slice_room hv
  apply tendsto_nhds_unique _ (b.local_limit.tendsto_at hv)
  apply (ht.eval (u := id) tendsto_id (b.local_limit.tendsto_at hw)).congr'
  filter_upwards [d.frames,d.range.slices j,d.range.slices k] with i hi he he'
  exact (hi.data.2.abel _ (he hj) _ (he' hk)).mpr (add_right_comm _ _ _)

structure Repeller (h g : ℂ → ℂ) (C : ℝ) : Prop extends Chart g C where
  omits : ∀ w ∈ outlet C, g w ≠ 0 ∧ ‖g w‖ ≤ 2/5
  abel : ∀ w ∈ outlet C, w+1 ∈ outlet C → h (g w) = g (w+1)

theorem Moving.repeller (d : Moving F X a₀ M h U C H n)
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes F a₀) z (h z)) :
    ∃ (g S : ℂ → ℂ) (m : ℕ), n ≤ m ∧ Repeller h g C ∧
      (∀ w ∈ outlet C, Moves (OutletSelectionLimit.shifted a₀ X) g w) ∧
      OutgoingRigidity.Trace g U h core C H (330*n) m S := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (n:ℝ) (2+330*n-C))
  obtain ⟨hh,ht⟩ := max_lt_iff.mp hm
  have hn : n ≤ m := Nat.cast_le (α := ℝ) |>.mp hh.le
  obtain ⟨hb,hi⟩ := d.range.child (d.frames.mono fun _ he => he.data.1)
    (d.frames.mono fun _ he => he.data.2)
  obtain ⟨g,S,hg,hs⟩ := OutgoingTrace.converge (d.system hn (by linarith)) hb hi
  exact ⟨g,S,m,hn,⟨hs.toChart,fun _ => d.omits hg hs.toChart,
    fun _ => d.abel hg hs.toChart hp⟩,fun _ => d.motion hg,hs⟩

end LeanLibrary.OutgoingPassage
