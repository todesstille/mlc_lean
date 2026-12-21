module

public import LeanLibrary.ComplexDynamics.CriticalChartBox.Box

/-! CriticalChartBox — Uniform. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartBox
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

/-- The box may be chosen first, independently of both periods. -/
theorem arbitrary (hr : 2 ≤ R) (hh : 3 ≤ H) :
    ∃ C > 0, ∀ M : ℝ, ∃ δ > 0, ∀ f ∈ baseClass, ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 →
    |a.im| ≤ a.re → M ≤ a⁻¹.re-C ∧ R ≤ a⁻¹.re-C ∧
      ∃ Y, NormalizedTransit.Normalized f a (a⁻¹.re-C) Y ∧ Approx f Y R H := by
  let L := 27+18*(R-1+H)
  have hl : 0 < L := by unfold L;linarith
  let ε := min NormalizedTransit.allowance (3/L)
  have hp := NormalizedTransit.allowance_pos
  have he : 0 < ε := lt_min hp (by positivity)
  obtain ⟨C,hC,hc⟩ := normalized_transit he
  refine ⟨C,hC,fun M => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := hc (max M R)
  refine ⟨δ,hδ,?_⟩
  intro f hf a ha hn hs
  obtain ⟨Z,hZ⟩ := PetalMotion.labels hf
  obtain ⟨hu,hv⟩ := hd _ hf _ ha hn hs
  obtain ⟨Y,hY,hy⟩ := hv _ hZ.toReference
  obtain ⟨g,j,hg,hj,rfl⟩ := hZ.shape
  obtain ⟨hm,hb⟩ := max_le_iff.mp hu
  exact ⟨hm,hb,Y,hY,hr,hh,g,j,ε,hg,hj,min_le_left _ _,
    (le_div_iff₀ hl).mp (min_le_right _ _),fun _ hz => (hy _ (box_band hb hz)).le⟩

/-- Already selected child panels provide the same data within the
fixed numerical comparison range. -/
theorem selected {d : FamilyReturn.Profile}
    (hu : CommonPetal.Prepared d f V a s l P N t Z Y φ) (hZ : PetalMotion.Label f Z)
    (hr : 2 ≤ R) (hh : 3 ≤ H) (hw : R ≤ P+1) (hb : R+H ≤ 10000000) :
    Approx f Y R H := by
  obtain ⟨g,j,hg,hj,rfl⟩ := hZ.shape
  refine ⟨hr,hh,g,j,NormalizedTransit.allowance,hg,hj,le_rfl,?_,
    fun _ hz => (hu.transport.close (box_band hw hz)).le⟩
  norm_num [NormalizedTransit.allowance,RegularOrbit.rad]
  linarith

end LeanLibrary.CriticalChartBox
