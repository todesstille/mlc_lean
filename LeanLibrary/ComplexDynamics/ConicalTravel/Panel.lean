module

public import LeanLibrary.ComplexDynamics.ConicalTravel.Depth

/-! ConicalTravel — Panel. -/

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

def threshold (d : Profile) := height d.D d.R d.J

theorem precise_depth (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hw : w ∈ band (a⁻¹.re-C+1)) (hx : w.re ≤ 4)
    (hh : threshold d + 32*m ≤ |w.im|) : Depth h a m (T h V a s w) := by
  obtain ⟨N,t,hN,b⟩ := e.data _ _ hb _ ha hn hr _ hs
  obtain ⟨h₁,_,_,h₂⟩ := e.setup.supply h V hb a ha hn hr
  have ha' := ball_subset_ball e.setup.small ha
  have p := e.setup.setup.start hb.base ha' ⟨hn,hr.trans (le_abs_self _)⟩ h₁
  have v := e.setup.setup.setup.provides h hb.base a ha' hn
  exact at_height p (h₂ N hN).1 ((theta_mono e.setup.setup.exclusion).trans v.valid)
    b.setup.transport b.setup.produced.1.bounded hw hx hh

theorem reflect_trip (b : Trip h a m x y) :
    Trip (mirror h) (angleMirror a) m (conj x) (conj y) := by
  constructor
  · rw [← mirror_twist h (mirror_rotation a),mirror_iterate]
    simp [mirror,b.last]
  intro j hj
  rw [← mirror_twist h (mirror_rotation a),mirror_iterate]
  simpa [mirror,localDisk] using b.stays j hj

theorem reflect (b : Depth (mirror h) (angleMirror a) m x) :
    Depth h a m (conj x) := by
  obtain ⟨⟨y,hb⟩,⟨z,hf⟩⟩ := b
  refine ⟨⟨conj y,?_⟩,⟨conj z,?_⟩⟩
  · simpa only [mirror_twice,mirror_twice_angle] using reflect_trip hb
  · simpa only [mirror_twice,mirror_twice_angle] using reflect_trip hf

end LeanLibrary.ConicalTravel
