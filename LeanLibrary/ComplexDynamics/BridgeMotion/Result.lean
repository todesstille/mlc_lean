module

public import LeanLibrary.ComplexDynamics.BridgeMotion.Inverse

/-! Holomorphic marked return and exact shifts in the high part of the strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BridgeMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)

include p hn in
theorem pad (b : Bridge h a D W N n w z) (hz : z-1 ∈ wide N) :
    Bridge h a D W N (n+1) w (z-1) := by
  have he : liftMap h a (extended h a W N (z-1)) = extended h a W N z := by
    rw [← p.wide_lift hz (by rw [sub_add_cancel];exact b.right),sub_add_cancel]
  refine ⟨b.left,hz,⟨by rw [iterate_succ_apply,he,b.flight.end_eq],?_⟩⟩
  rintro (_|i) hi
  · exact p.wide_inside hn hz
  rw [iterate_succ_apply,he]
  exact b.flight.stays i (Nat.le_of_succ_le_succ hi)

include p hn in
theorem high_start (b : Window a D r N n) (hw : eligible D r N n w) :
    let z := start h a D W N n w
    Bridge h a D W N n w z ∧ a⁻¹.re-5002*r ≤ z.re ∧ z.re ≤ a⁻¹.re-r ∧
      ‖z-(w+a⁻¹)‖ ≤ 230*r := by
  obtain ⟨z,hz,ht⟩ := high_bridge p hn b hw
  dsimp only
  rw [start_eq p hn hz]
  exact ⟨hz,ht⟩

include p hn in
theorem high_analytic (b : Window a D r N n) (hw : eligible D r N n w) :
    AnalyticAt ℂ (start h a D W N n) w ∧ deriv (start h a D W N n) w ≠ 0 ∧
    ∀ᶠ t in 𝓝 w, (twist h (turn a))^[n]
        (projected h a W N (start h a D W N n t)) = projected h a W N t := by
  have hz := (high_start p hn b hw).1
  exact ⟨start_analytic p hn hz,start_regular p hn hz,
    (local_bridge p hn hz).mono fun _ ht => ht.project p⟩

include p hn in
theorem high_add (b : Window a D r N n) (hw : eligible D r N n w)
    (ht : w+1 ∈ wide N) :
    start h a D W N n (w+1) = start h a D W N n w + 1 := by
  obtain ⟨hz,_,hh,_⟩ := high_start p hn b hw
  apply start_eq p hn (unit_step p hn hz ht ?_)
  rw [wide,mem_ofPred_eq,add_re,one_re]
  exact ⟨by linarith [hz.right.1],by linarith [b.deficit]⟩

end LeanLibrary.BridgeMotion
