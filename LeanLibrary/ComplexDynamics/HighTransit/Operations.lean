module

public import LeanLibrary.ComplexDynamics.HighTransit.Flight

/-! Deck translation, uniqueness, concatenation and analytic dependence of a flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {m : ℕ}

theorem Flight.join (c : Flight h a D n z w) (d : Flight h a D m w v) :
    Flight h a D (n+m) z v := by
  constructor
  · rw [Nat.add_comm,iterate_add_apply,c.end_eq,d.end_eq]
  intro j hj
  rcases le_or_gt j n with h|h
  · exact c.stays j h
  rw [← Nat.sub_add_cancel h.le,iterate_add_apply,c.end_eq]
  exact d.stays (j-n) (by omega)

theorem Flight.init (c : Flight h a D (n+1) z w) :
    Flight h a D n z ((liftMap h a)^[n] z) :=
  ⟨rfl,fun _ hi => c.stays _ (Nat.le_succ_of_le hi)⟩

theorem Flight.unique (p : Passage h a D R ρ W) (c : Flight h a D n z w)
    (d : Flight h a D n v w) : z = v := by
  induction n generalizing w with
  | zero => exact c.end_eq.trans d.end_eq.symm
  | succ n ih =>
    have he := c.end_eq.trans d.end_eq.symm
    rw [iterate_succ_apply',iterate_succ_apply'] at he
    have hh := p.lift.injective (c.stays n (by omega)) (d.stays n (by omega)) he
    exact ih c.init ⟨hh.symm,d.init.stays⟩

theorem Flight.translate (p : Passage h a D R ρ W) (c : Flight h a D n z w) :
    Flight h a D n (z+a⁻¹) (w+a⁻¹) := by
  have he (m : ℕ) : (liftMap h a)^[m] (z+a⁻¹) = (liftMap h a)^[m] z + a⁻¹ := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',ih,p.lift.periodic]
  refine ⟨by rw [he,c.end_eq],fun i hi => ?_⟩
  rw [he]
  simpa only [Int.cast_one,one_div] using (theta_translate (a := a) 1).mpr (c.stays i hi)

theorem Flight.analytic (p : Passage h a D R ρ W) (c : Flight h a D n z w) :
    AnalyticAt ℂ ((liftMap h a)^[n]) z := by
  induction n generalizing w with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (p.lift.analytic _ (c.stays n (by omega))).comp (ih c.init)

theorem Flight.project (p : Passage h a D R ρ W) (c : Flight h a D n z w) :
    (twist h (turn a))^[n] (tau a (fixedPt h a) z) = tau a (fixedPt h a) w := by
  induction n generalizing w with
  | zero => rw [← c.end_eq];rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih c.init,← p.lift.equation _ (c.stays n (by omega)),
      ← iterate_succ_apply' (liftMap h a) n z,c.end_eq]

theorem path_flight (p : Passage h a D R ρ W) (hw : w ∈ strip)
    (hn : (n:ℝ)+reserve R D ≤ a⁻¹.re) : Flight h a D n (W w) (path h a W w n) :=
  ⟨rfl,fun _ hi => p.inside hw (limit_index hn hi)⟩

end LeanLibrary.HighTransit
