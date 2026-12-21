module

public import LeanLibrary.ComplexDynamics.ConicalTravel.Clear

/-! ConicalTravel — Forward. -/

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

theorem advance (p : Passage h a D R ρ W) (m : ℕ)
    (hx : closedBall x (2*(m:ℝ)+2) ⊆ theta a D) :
    ∃ y, Flight h a D m x y ∧ ‖y-x‖ ≤ 2*(m:ℝ) := by
  induction m with
  | zero =>
    refine ⟨x,⟨rfl,?_⟩,by simp⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hx (mem_closedBall_self (by norm_num))
  | succ m ih =>
    rw [Nat.cast_succ] at hx ⊢
    obtain ⟨v,hv,hd⟩ := ih ((closedBall_subset_closedBall (by linarith)).trans hx)
    have h₁ : v ∈ theta a D := hx (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
    have ht := p.shift _ h₁
    unfold error at ht
    have h₂ : ‖liftMap h a v-x‖ ≤ 2*((m:ℝ)+1) := by
      have hh := norm_add_le (liftMap h a v - (v+1)) (v-x+1)
      rw [show liftMap h a v-(v+1)+(v-x+1) = liftMap h a v-x by ring] at hh
      have he := norm_add_le (v-x) (1:ℂ)
      rw [norm_one] at he
      linarith
    refine ⟨_,⟨?_,?_⟩,h₂⟩
    · rw [iterate_succ_apply',hv.end_eq]
    intro i hi
    rcases (Nat.le_succ_iff.mp hi) with hi|rfl
    · exact hv.stays _ hi
    rw [iterate_succ_apply',hv.end_eq]
    exact hx (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))

def Depth (h : ℂ → ℂ) (a : ℂ) (m : ℕ) (x : ℂ) :=
  (∃ y, Trip h a m y x) ∧ (∃ z, Trip h a m x z)

theorem depth (p : Passage h a D R ρ W) (hv : theta a D ⊆ liftDomain h a)
    (hx : closedBall x (2*(m:ℝ)+2) ⊆ theta a D) :
    Depth h a m (tau a (fixedPt h a) x) := by
  obtain ⟨_,hb,_⟩ := backtrack p m hx
  obtain ⟨_,hf,_⟩ := advance p m hx
  exact ⟨⟨_,project_flight p hv hb⟩,⟨_,project_flight p hv hf⟩⟩

end LeanLibrary.ConicalTravel
