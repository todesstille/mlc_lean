module

public import LeanLibrary.ComplexDynamics.LocalShift.Result

/-! An analytic parent chart on both unbounded cones. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}

def Visit (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (H : ℝ) (z : ℂ) (k : ℤ) (y : ℂ) :=
  z+(k:ℂ) ∈ LocalShift.entry H ∧ Shift h a (-k) (U (z+k)) y

def sheet (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (H : ℝ) (z : ℂ) :=
  Classical.epsilon (fun y => ∃ k, Visit h a U H z k y)

theorem Visit.change (d : LocalShift.Strip h a U B H) (p : Visit h a U H z k y)
    (ht : z+(k':ℂ) ∈ LocalShift.entry H) : Visit h a U H z k' y := by
  have hh := d.between ht p.1 (k := k-k') (by push_cast;ring)
  have he := hh.trans p.2
  rw [show k-k'+ -k = -k' by omega] at he
  exact ⟨ht,he⟩

theorem Visit.eq (d : LocalShift.Strip h a U B H) (p : Visit h a U H z k y) :
    sheet h a U H z = y := by
  have he : ∃ w, ∃ i, Visit h a U H z i w := ⟨y,k,p⟩
  obtain ⟨i,hi⟩ := Classical.epsilon_spec he
  exact ((hi.change d p.1).2).unique p.2 d.input

theorem entry_open (H : ℝ) : IsOpen (LocalShift.entry H) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt continuous_const continuous_im.abs))

theorem Visit.analytic (d : LocalShift.Strip h a U B H) (p : Visit h a U H z k y) :
    AnalyticAt ℂ (sheet h a U H) z := by
  obtain ⟨F,hF,hg⟩ := p.2.germ d.input
  have ha : AnalyticAt ℂ (fun w : ℂ => U (w+k)) z :=
    (d.normal.analytic _ (d.inside p.1)).fun_comp (f := fun w : ℂ => w+k)
      (analyticAt_id.fun_add analyticAt_const)
  apply (hF.comp_of_eq ha rfl).congr
  have hc : ContinuousAt (fun w : ℂ => w+k) z := by fun_prop
  filter_upwards [hc ((entry_open H).mem_nhds p.1),ha.continuousAt.eventually hg] with w hw hf
  exact (Visit.eq d (k := k) (z := w) ⟨hw,hf⟩).symm

end LeanLibrary.ConicalChart
