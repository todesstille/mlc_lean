module

public import LeanLibrary.ComplexDynamics.ChildOverlap.Omission

/-! ChildOverlap — Order. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildOverlap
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

/-- If the digit is long, *every* such central pair lies in the correct
order on the two sides of the physical flight. -/
theorem admissible (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (hn : elapsed s b l E φ x y = m)
    (hx : x ∈ band B) (hy : y ∈ band B) (hl : 2 ≤ y.re)
    (hu : y.re + l ≤ (m:ℝ)+1) (hv : MapsTo U (band B) V) :
    Travel (twist h (turn a)) V m (U x) (U y) := by
  obtain ⟨i,w,hw,hc,he,hr⟩ := resolve_lift q g ht
  have hh : (E i w - w + l + y - x).re = (m:ℂ).re := congrArg Complex.re (hr.symm.trans hn)
  simp only [sub_re,add_re,natCast_re] at hh
  have ho : x.re ≤ (E i w).re := by linarith [hw.1.1]
  obtain ⟨j,hj⟩ := ordered q.sign hc ho
  obtain ⟨r,hu'⟩ := ordered q.sign he (hw.1.2.trans hl)
  have he' : (m:ℂ) = ((j+l+r:ℕ):ℂ) := by
    rw [← hn,hr,← hj,← hu']
    push_cast
    ring
  have hm : m = j+l+r := by exact_mod_cast he'
  have hb := inside (q.patch.range _ _ hw)
  have hw' : w ∈ band B := ⟨hw.1.1,(hw.1.2.trans hl).trans hy.2⟩
  rw [hm]
  exact CylinderGerm.travel_add
    (CylinderGerm.travel_add (travel_band q.normal hv hx hb hj) (q.paths _ _ hw))
    (travel_band q.normal hv hw' hy hu')

theorem shifted (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (hn : elapsed s b l E φ x y = m)
    (i : ℤ) (hx : x+i ∈ band B) (hy : y+i ∈ band B) (hl : 2 ≤ (y+i).re)
    (hu : (y+i).re + l ≤ (m:ℝ)+1) (hv : MapsTo U (band B) V) :
    Travel (twist h (turn a)) V m (U (x+i)) (U (y+i)) := by
  have hp (z : ℂ) : liftPoint s (z+i) = liftPoint s z := by
    unfold liftPoint
    congr 1
    unfold cylinder
    rw [CylinderProjection.factor_eq (by rcases q.sign with rfl|rfl <;> norm_num)]
    exact ⟨if s = 1 then -i else i,by rcases q.sign with rfl|rfl <;> norm_num⟩
  refine admissible q g (by simpa only [transition,hp] using ht) ?_ hx hy hl hu hv
  rw [elapsed,hp]
  unfold elapsed at hn
  linear_combination hn

end LeanLibrary.ChildOverlap
