module

public import LeanLibrary.ComplexDynamics.CriticalChartStep.Edge

/-! CriticalChartStep — Vertex. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartStep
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

def narrow (z : ℂ) := |z.re| < 1

def criticalLift (a : ℂ) (G U : ℂ → ℂ) (z : ℂ) := PetalExtension.extend a G U (z+1)

theorem inside_left (c : MarkedCut.Clear h a B U) (hz : narrow z) :
    z+1 ∈ PetalExtension.closedStrip (B-1) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  constructor <;> rw [add_re,one_re] <;> linarith [c.room]

theorem next_cut (c : MarkedCut.Clear h a B U) (hz : narrow z) :
    z+2 ∈ band B ∧ 1 < (z+2).re ∧ (z+2).re ≤ 3 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  have he : (z+2).re = z.re+2 := by simp
  change (1 ≤ (z+2).re ∧ (z+2).re ≤ B) ∧ _
  rw [he]
  refine ⟨⟨by linarith,by linarith [c.room]⟩,by linarith,by linarith⟩

theorem point_analytic (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (hz : narrow z) : AnalyticAt ℂ (criticalLift a G U) z := by
  have hn : z+1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    rw [add_re,one_re,zero_re] at hh
    linarith [(abs_lt.mp hz).1]
  exact (PetalExtension.analytic c p (inside_left c hz) hn).comp (f := fun z => z+1)
    (analyticAt_id.add analyticAt_const)

theorem point_inj (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (hx : narrow x) (hy : narrow y)
    (he : criticalLift a G U x = criticalLift a G U y) : x = y :=
  add_right_cancel (PetalExtension.univalent c p (inside_left c hx) (inside_left c hy) he)

theorem point_mark (c : MarkedCut.Clear h a B U) :
    criticalLift a G U 0 = criticalValue := by rw [criticalLift,zero_add,PetalExtension.mark c]

theorem first (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (hx : narrow x) :
    Travel (twist h (turn a)) (PetalExtension.source S₀ a) 1
      (criticalLift a G U x) (U (x+2)) := by
  have he : twist h (turn a) (criticalLift a G U x) = U (x+2) := by
    rw [criticalLift,PetalExtension.forward c p (inside_left c hx),add_assoc,one_add_one_eq_two]
  refine ⟨he,?_⟩
  rintro (_|j) hj
  · exact ⟨PetalExtension.domain c p (inside_left c hx),(PetalExtension.avoids c p
      (inside_left c hx)).1⟩
  have hj' : j = 0 := by omega
  rw [hj',iterate_one,he]
  exact ⟨within_source c.toNormalized p.based (next_cut c hx).1,
    (c.avoids (next_cut c hx).1).1⟩

theorem through_successor (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (hn : elapsed s b l E φ x y = m)
    (hx : narrow x) (hy : narrow y) :
    Travel (twist h (turn a)) (PetalExtension.source S₀ a) (m+1)
      (criticalLift a G U x) (U (y+2)) := by
  have hh := move q g ht hn (i := 2) (j := 2) (d := m) rfl
  simp only [Nat.cast_ofNat] at hh
  rw [Nat.add_comm]
  exact CylinderGerm.travel_add (first c p hx)
    (hh (next_cut c hx).1 (next_cut c hy).1 (next_cut c hx).2.2 (next_cut c hy).2.1
      (within_source c.toNormalized p.based))

theorem direct (c : MarkedCut.Clear h a B U) (p : CriticalInverse.Principal h S₀ G)
    (q : Full h (PetalExtension.source S₀ a) a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (hn : elapsed s b l E φ x y = m)
    (hm : 0 < m) (hx : narrow x) (hy : narrow y) (hy' : 0 < y.re) :
    Travel (twist h (turn a)) (PetalExtension.source S₀ a) m
      (criticalLift a G U x) (criticalLift a G U y) := by
  have he : 1 < (y+1).re := by simp [hy']
  have hh := move q g ht hn (i := 2) (j := 1) (d := m-1) (by omega)
  simp only [Nat.cast_ofNat,Nat.cast_one] at hh
  have hd := hh (next_cut c hx).1 (PetalExtension.to_band (inside_left c hy) he.le)
    (next_cut c hx).2.2 he (within_source c.toNormalized p.based)
  have hc := CylinderGerm.travel_add (first c p hx) hd
  rw [show 1+(m-1) = m by omega] at hc
  change Travel _ _ _ _ (PetalExtension.extend a G U (y+1))
  rwa [PetalExtension.right_value he.le]

end LeanLibrary.CriticalChartStep
