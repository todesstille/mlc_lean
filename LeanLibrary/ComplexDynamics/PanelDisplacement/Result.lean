module

public import LeanLibrary.ComplexDynamics.PanelDisplacement.Flight

/-! PanelDisplacement — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelDisplacement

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

/-- Closeness to a single integer at just one point fixes the return time. -/
theorem pin {q : ℂ} (hi : ∃ k : ℤ, q = k) (hd : ‖q - k‖ < 1) : q = k := by
  obtain ⟨j,rfl⟩ := hi
  by_contra hn
  have hn' : 0 < |j-k| := abs_pos.mpr (sub_ne_zero.mpr (fun e => hn (by rw [e])))
  have hh : 1 ≤ |j-k| := by omega
  rw [← Int.cast_sub,norm_intCast] at hd
  exact (not_lt.mpr (by exact_mod_cast hh)) hd

theorem on_overlap {X : Type*} [TopologicalSpace X] {D : Set X} {Z T : X → ℂ}
    (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (hc : IsPreconnected D) (hz : ContinuousOn Z D) (ht : ContinuousOn T D)
    (hr : ∀ x ∈ D, transition s b φ (Z x) (T x)) {x : X} (hx : x ∈ D)
    (ha : ‖elapsed s b l E φ (Z x) (T x) - n‖ < 1)
    (hv : MapsTo U (band B) V) {y : X} (hy : y ∈ D)
    (hs : straddles s B E (Z y) (T y)) :
    Travel (twist h (turn a)) V n (U (Z y)) (U (T y)) := by
  refine physical p d hv (hr y hy) hs ?_
  rw [coherent p d hc hz ht hr hy hx]
  simpa using pin (k := (n:ℤ)) (whole p d (hr x hx)) (by simpa using ha)

/-- For an atlas located near the far end of the parent band we only need coordinate
bounds at the point where a physical orbit is requested. -/
theorem marked {X : Type*} [TopologicalSpace X] {D : Set X} {Z T : X → ℂ}
    {C : ℝ} {S₀ : Set ℂ} (hh : CriticalInverse.Based h S₀)
    (p : Full h (PetalExtension.source S₀ a) a s U B l E)
    (d : Rotated s b (projection s E) φ)
    (pe : LocatedReturn.NearEnd a C (cell s) E)
    (hc : IsPreconnected D) (hz : ContinuousOn Z D) (ht : ContinuousOn T D)
    (hr : ∀ x ∈ D, transition s b φ (Z x) (T x)) {x : X} (hx : x ∈ D)
    (ha : ‖elapsed s b l E φ (Z x) (T x) - n‖ < 1) {y : X} (hy : y ∈ D)
    (hs : Z y ∈ band B) (hf : T y ∈ band B) (hl : (Z y).re ≤ a⁻¹.re-C)
    (hu : 2 ≤ (T y).re) :
    Travel (twist h (turn a)) (PetalExtension.source S₀ a) n (U (Z y)) (U (T y)) :=
  on_overlap p d hc hz ht hr hx ha (within_source p.normal hh) hy
    ⟨hs,hf,hu,fun i w hw _ => hl.trans (pe i w hw)⟩

end LeanLibrary.PanelDisplacement
