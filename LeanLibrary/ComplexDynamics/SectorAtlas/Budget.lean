module

public import LeanLibrary.ComplexDynamics.UniformReturn.Result

/-! Simultaneous choice of the constants in the low and high return constructions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

def markSize (J : ℕ) : ℝ := 2*(J:ℝ)+1

structure Budget (R C : ℝ) (J : ℕ) (r : ℝ) (n : ℕ) : Prop where
  large : 10^13 ≤ r
  drift : 8*tolerance+4 ≤ r
  reserve : R+1 ≤ r
  height : cutoff+markSize J ≤ r
  front : C+2 ≤ r
  back : C+J+3+((J:ℝ)+1)+markSize J+2 ≤ r
  early : 4*r+markSize J+3 ≤ n
  late : (n:ℝ) ≤ 100*r
  deep : 10^13 ≤ (n:ℝ)

theorem budget (R C : ℝ) (J : ℕ) : ∃ r n, Budget R C J r n := by
  obtain ⟨r,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    ((eventually_ge_atTop ((10:ℝ)^13)).and ((eventually_ge_atTop (8*tolerance+4)).and
      ((eventually_ge_atTop (R+1)).and ((eventually_ge_atTop (cutoff+markSize J)).and
        ((eventually_ge_atTop (C+2)).and
          (eventually_ge_atTop (C+J+3+((J:ℝ)+1)+markSize J+2))))))).exists
  have hc : 0 ≤ cutoff := by norm_num [cutoff]
  have hl := Nat.le_ceil (10*r)
  refine ⟨r,⌈10*r⌉₊,h₁,h₂,h₃,h₄,h₅,h₆,by linarith,?_,by linarith⟩
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 10*r)]

theorem Budget.peak (q : Budget R C J r n) (hD : 0 ≤ D) :
    10^13 ≤ threshold D n (markSize J) := by
  unfold threshold markSize
  linarith [q.deep,Nat.cast_nonneg (α := ℝ) J,show 0 ≤ cutoff by norm_num [cutoff]]

theorem Budget.fit (q : Budget R C J r n)
    (ht : 10000*r ≤ a⁻¹.re) (hc : 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re)
    (hN : a⁻¹.re-C-2 ≤ (N:ℝ)) (hj : J+2 ≤ N) (hm : Mark h a W N J t) :
    Space a t (a⁻¹.re-(C+J+3)) R r N (J+1) ∧ HighTransit.Window a D r N n ∧
    Band t r N n ∧ ‖t‖ ≤ markSize J := by
  have hb : ‖t‖ ≤ markSize J := hm.bounded
  have hf : a⁻¹.re ≤ N+r := by linarith [q.front]
  have hx : -(1/32) < t.re := hm.inside.1
  have hi : (J:ℝ)+2 ≤ (N:ℝ) := by exact_mod_cast hj
  refine ⟨⟨q.drift,q.reserve,by linarith [q.height],hf,ht,?_⟩,
    ⟨q.drift,hf,ht,q.late,hc⟩,⟨by linarith,by linarith [hm.left],?_⟩,hb⟩
  · rw [Nat.cast_succ];linarith [q.back]
  · linarith [q.early,Complex.re_le_norm t]

end LeanLibrary.SectorAtlas
