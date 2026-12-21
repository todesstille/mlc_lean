module

public import LeanLibrary.ComplexDynamics.ChildLift.Clock

/-! ChildLift — Cuts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildLift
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

/-- Translating the two cuts independently changes the elapsed time by their
difference. Only the cuts have to be inside the parent band. -/
theorem translates (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (htime : elapsed s b l E φ x y = m)
    {i j : ℤ} {d : ℕ} (ht' : (d:ℤ) + i = (m:ℤ) + j)
    (hv : MapsTo U (band B) V) (hs : straddles s B E (x+i) (y+j)) :
    Travel (twist h (turn a)) V d (U (x+i)) (U (y+j)) := by
  have hp (z : ℂ) (k : ℤ) : liftPoint s (z+k) = liftPoint s z := by
    have hu : Complex.exp (factor s * k) = 1 := by
      have hh := Complex.exp_int_mul_two_pi_mul_I k
      rcases q.sign with rfl|rfl
      · simpa [factor,kappa,mul_comm (k:ℂ)] using hh
      · simpa [factor,kappa,mul_comm (k:ℂ),Complex.exp_neg] using congrArg Inv.inv hh
    change criticalValue * Complex.exp (factor s * (z+k)) = _
    rw [mul_add,Complex.exp_add,hu,mul_one]
    rfl
  have ht'' : transition s b φ (x+i) (y+j) := by
    simpa only [transition,hp] using ht
  apply physical q g hv ht'' hs
  rw [elapsed,hp]
  unfold elapsed at htime
  have he : (d:ℂ)+i = (m:ℂ)+j := by exact_mod_cast ht'
  linear_combination htime - he

theorem marked_cuts (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (ht : transition s b φ x y) (htime : elapsed s b l E φ x y = m)
    {i j : ℤ} {d : ℕ} (ht' : (d:ℤ) + i = (m:ℤ) + j)
    (hv : MapsTo U (band B) V) (hx : x+i ∈ band B) (hy : y+j ∈ band B)
    (hl : (x+i).re ≤ 3) (hu : 2 ≤ (y+j).re) :
    Travel (twist h (turn a)) V d (U (x+i)) (U (y+j)) :=
  translates q g ht htime ht' hv (central q hx hy hl hu)

end LeanLibrary.ChildLift
