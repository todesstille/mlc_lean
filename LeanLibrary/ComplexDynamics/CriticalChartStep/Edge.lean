module

public import LeanLibrary.ComplexDynamics.ChildOverlap.Result

/-! The critical normalization of the return on a connected overlap. -/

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

/-- The right cut can lie anywhere strictly beyond the left edge.
In particular it need not have real part at least two. -/
theorem first_edge (hs : Sign s) (hw : w ∈ CubicLog.strip)
    (hy : 1 < y.re) (hc : cylinder s w = cylinder s y) : w.re ≤ y.re := by
  rcases (AlignedReturn.cylinder_eq hs).mp hc with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj,sub_re,natCast_re]
    exact sub_le_self _ (by positivity)
  have he := congrArg Complex.re hj
  rw [sub_re,natCast_re] at he
  by_cases hn : j = 0
  · simp [hn] at he
    exact he.ge
  have ht : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  linarith [hw.2]

theorem passage (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (hn : elapsed s b l E φ x y = m)
    (hx : x ∈ band B) (hy : y ∈ band B) (hl : x.re ≤ 3) (hu : 1 < y.re)
    (hv : MapsTo U (band B) V) :
    Travel (twist h (turn a)) V m (U x) (U y) := by
  obtain ⟨i,w,hw,hc,he,hr⟩ := resolve_lift q g ht
  have ho := hl.trans (q.patch.range _ _ hw).1
  obtain ⟨j,hj⟩ := ordered q.sign hc ho
  have hw' := first_edge q.sign hw.1 hu he
  obtain ⟨r,hu'⟩ := ordered q.sign he hw'
  have he' : (m:ℂ) = ((j+l+r:ℕ):ℂ) := by
    rw [← hn,hr,← hj,← hu']
    push_cast
    ring
  have hm : m = j+l+r := by exact_mod_cast he'
  have hb := inside (q.patch.range _ _ hw)
  have hw'' : w ∈ band B := ⟨hw.1.1,hw'.trans hy.2⟩
  rw [hm]
  exact CylinderGerm.travel_add
    (CylinderGerm.travel_add (travel_band q.normal hv hx hb hj) (q.paths _ _ hw))
    (travel_band q.normal hv hw'' hy hu')

theorem shifted_point (hs : Sign s) (x : ℂ) (j : ℕ) :
    liftPoint s (x+j) = liftPoint s x := by
  unfold liftPoint
  rw [(AlignedReturn.cylinder_eq hs (z := x+j) (w := x)).mpr (Or.inr ⟨j,by ring⟩)]

theorem move (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (hn : elapsed s b l E φ x y = m)
    {i j d : ℕ} (ht' : d+i=m+j)
    (hx : x+i ∈ band B) (hy : y+j ∈ band B) (hl : (x+i).re ≤ 3) (hu : 1 < (y+j).re)
    (hv : MapsTo U (band B) V) :
    Travel (twist h (turn a)) V d (U (x+i)) (U (y+j)) := by
  refine passage q g (by simpa only [transition,shifted_point q.sign] using ht) ?_ hx hy hl hu hv
  rw [elapsed,shifted_point q.sign]
  unfold elapsed at hn
  have he : (d:ℂ)+i = (m:ℂ)+j := by exact_mod_cast ht'
  linear_combination hn - he

end LeanLibrary.CriticalChartStep
