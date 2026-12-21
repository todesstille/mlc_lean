module

public import LeanLibrary.ComplexDynamics.EndSlope.Result

/-! Extend the limiting difference to all fixed finite lifts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndDisplacement

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.EndSlope
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {d u' : ℕ → ℂ}

open LeanLibrary.FixedPointFactor

theorem fixed (p : Input h a) (e : AtEnd h a d s b) :
    Tendsto (twist h (turn a)) (𝓝 s) (𝓝 s) := by
  have he : s ∈ ({0, sigma h (turn a)} : Set ℂ) := by
    rcases e.side with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact Or.inl rfl
    exact Or.inr rfl
  rw [← fixed_set p.base p.window_mem] at he
  have ht := (twist_holomorphic (factor_data p.base p.window_mem) s e.small).continuousAt.tendsto
  rwa [he.2] at ht

theorem finite_shift (p : Passage h a D R ρ W) (e : AtEnd h a d s b)
    (hu : Tendsto (fun j => tau a (fixedPt h a) (u' j)) atTop (𝓝 s))
    (hv : ∀ᶠ j in atTop, ∀ i ≤ n, (liftMap h a)^[i] (u' j) ∈ theta a D) :
    Tendsto (fun j => (liftMap h a)^[n] (u' j) - u' j) atTop (𝓝 (n*b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := hv.mono fun _ h i (hi : i ≤ n) => h i (Nat.le_succ_of_le hi)
    have ht : Tendsto (fun j => tau a (fixedPt h a) ((liftMap h a)^[n] (u' j))) atTop (𝓝 s) := by
      apply (((fixed p.control.input e).iterate n).comp hu).congr'
      filter_upwards [hh] with j hj
      exact (Flight.project p (show Flight h a D n (u' j) ((liftMap h a)^[n] (u' j)) from
        ⟨rfl,hj⟩))
    have hc := (increment_analytic p.control.input _ e.small).continuousAt.tendsto.comp ht
    rw [e.step] at hc
    rw [Nat.cast_succ,add_mul,one_mul]
    apply ((ih hh).add hc).congr'
    filter_upwards with j
    rw [iterate_succ_apply',liftMap,comp_apply]
    ring

end LeanLibrary.EndDisplacement
