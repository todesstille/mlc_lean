module

public import LeanLibrary.ComplexDynamics.MovingMark.Mark

/-! The coordinate of the marked critical iterate is holomorphic on parameter disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingMark

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.CriticalTransit LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

variable {F H : ℂ → ℂ → ℂ} {U V : Set ℂ} {p q : ℂ} {y b : ℂ → ℂ} {M : ℝ}

variable {A : ℂ → ℂ} {D₀ r₀ R₀ : ℝ} {N J : ℕ}

theorem critical_variation (ha : AnalyticOnNhd ℂ A U)
    (hj : AnalyticOnNhd ℂ (uncurry H) (U ×ˢ ball 0 (1/2)))
    (ht : ∀ p ∈ U, tracked (H p) (A p) J) :
    AnalyticOnNhd ℂ (fun p => orbit (H p) (A p) J) U := by
  induction J with
  | zero => exact fun _ _ => analyticAt_const
  | succ J ih =>
    have hv := ih (fun p hp i hi => ht p hp i (Nat.le_succ_of_le hi))
    intro p hp
    have hc : turn (A p) * orbit (H p) (A p) J ∈ ball (0:ℂ) (1/2) :=
      mem_ball_zero_iff.mpr (by linarith [ht p hp J (Nat.le_succ J)])
    have hu := ((turn_jet.1 _ (mem_univ _)).comp (ha p hp)).fun_mul (hv p hp)
    simp only [orbit_step]
    exact (hj _ ⟨hp,hc⟩).comp (analyticAt_id.prod hu)

def coordinates (H : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (R : ℝ) (N : ℕ) (p : ℂ) :=
  projected (H p) (A p) (initial (H p) (A p) R) N

structure Moving (H : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (U : Set ℂ)
    (D₀ r₀ R₀ ε ρ D R : ℝ) (N : ℕ) : Prop where
  setup : Parameters D₀ r₀ R₀ ε ρ D R
  domain : IsOpen U
  angle : AnalyticOnNhd ℂ A U
  joint : AnalyticOnNhd ℂ (uncurry H) (U ×ˢ ball 0 (1/2))
  base : ∀ p ∈ U, H p ∈ baseClass
  range : MapsTo A U (ball (0:ℂ) r₀)
  sectorial : ∀ p ∈ U, sector (A p)
  room : ∀ p ∈ U, 32*R ≤ (A p)⁻¹.re
  length : ∀ p ∈ U, (N:ℝ)+reserve R D ≤ (A p)⁻¹.re

variable (m : Moving H A U D₀ r₀ R₀ ε ρ D R N)
include m

theorem Moving.charts : Bounded (coordinates H A R N) U (wide N) (radius/4) := by
  have he (p : ℂ) (hp : p ∈ U) := m.setup.start (m.base p hp) (m.range hp)
    (m.sectorial p hp) (m.room p hp)
  refine ⟨m.domain,wide_open _,?_,fun z hz => (m.setup.variation m.domain m.angle m.joint
    m.base m.range m.sectorial m.room m.length hz).2,?_⟩
  · intro p hp z hz
    have hs := he p hp
    have ht := hs.wide_inside (m.length p hp) hz
    exact (tau_analytic _ _ _ (hs.lift.inputs ht)).comp
      (f := extended (H p) (A p) (initial (H p) (A p) R) N) (hs.wide_analytic (m.length p hp) _ hz)
  · intro p hp z hz
    have ht := (he p hp).wide_inside (m.length p hp) hz
    have hs := m.setup.setup.provides _ (m.base p hp) _ (m.range hp) (m.sectorial p hp).1
    exact (mem_ball_zero_iff.mp (hs.valid (theta_mono m.setup.exclusion ht)).2).le

theorem Moving.mark (hy : ∀ p ∈ U, Mark (H p) (A p) (coordinates H A R N p) N J (y p)) :
    AnalyticOnNhd ℂ y U := by
  refine m.charts.analytic_mark ?_ (fun _ hp => (hy _ hp).inside)
    (fun p hp => (hy p hp).value) (critical_variation m.angle m.joint
      (fun p hp => (hy p hp).tracking))
  intro p hp
  exact (m.setup.start (m.base p hp) (m.range hp)
    (m.sectorial p hp) (m.room p hp)).wide_unique (m.length p hp)

theorem Moving.translated (hy : ∀ p ∈ U, Mark (H p) (A p) (coordinates H A R N p) N J (y p))
    (hz : ∀ p ∈ U, y p+z ∈ wide N) :
    AnalyticOnNhd ℂ (fun p => coordinates H A R N p (y p + z)) U :=
  m.charts.along (y := fun p => y p + z) (fun _ hp => hz _ hp)
    (fun _ hp => (m.mark hy _ hp).add analyticAt_const)

end LeanLibrary.MovingMark
