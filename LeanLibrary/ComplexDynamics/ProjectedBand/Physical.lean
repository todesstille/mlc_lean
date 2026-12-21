module

public import LeanLibrary.ComplexDynamics.ProjectedBand.Entry

/-! ProjectedBand — Physical. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ProjectedBand

open Complex Function Set Filter Metric Topology

open LeanLibrary.ExternalBand LeanLibrary.PhysicalFlightMarks LeanLibrary.RootPetal
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledIteration LeanLibrary.HolomorphicCollar LeanLibrary.LiftedHorn

variable {c u v w z x : ℂ} {n l m q M : ℕ} {Y G : ℂ → ℂ → ℂ}
variable {C δ K h R D ρ t : ℝ} {S A : Set ℂ}
open LeanLibrary.PrimaryFlightWindow

def fullReturn (n : ℕ) (u : ℂ) := (quadraticMap (plane n u))^[n+1]
def factor (n : ℕ) := (2:ℝ)^(n+1)
def band (n : ℕ) (h : ℝ) := ExternalBand.segment h (factor n)
def chart (n m : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (v u z : ℂ) :=
  printMark n m C δ Y u (raw n v u z)

theorem big (n : ℕ) : 1 < factor n :=
  one_lt_pow₀ (by norm_num) (by omega)

theorem raw_axis (n : ℕ) (v u : ℂ) (t : ℝ) : raw n v u t = goal n v u t :=
  real_axis _ _ _

theorem chart_axis (n m : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (v u : ℂ) (t : ℝ) :
    chart n m C δ Y v u t = output n m C δ Y v u t := by
  rw [chart,raw_axis];rfl


structure Window (n l m : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ)
    (v : ℂ) (h ρ K D R : ℝ) (S : Set ℂ) : Prop where
  height : ∀ z ∈ S, h ≤ z.re
  safe : ∀ u ∈ ball (-1:ℂ) ρ, ∀ z ∈ S,
    Safe n l m C δ Y G u K D R (raw n v u z) (-D)

theorem real_window (g : Frame n l m M C δ Y G v h ρ K D R) :
    Window n l m C δ Y G v h ρ K D R (band n h) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact ht.1
  rintro p hp _ ⟨t,ht,rfl⟩
  have hh := g.y p hp _ ht
  rw [raw_axis]
  unfold Safe
  rw [sub_neg_eq_add]
  exact hh

theorem regular (g : Frame n l m M C δ Y G v h ρ K D R)
    (hS : Window n l m C δ Y G v h ρ K D R S)
    (hu : u ∈ ball (-1:ℂ) ρ) (hz : z ∈ S) :
    ContinuousAt (uncurry (raw n v)) (u,z) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (u,z),
        ready n l m C δ Y p.1 (raw n v p.1 p.2) ∧
        ‖RootPetal.clock n m C δ Y p.1 (raw n v p.1 p.2)‖ < R+1 ∧
        chart n m C δ Y v p.1 p.2 ∈ ball (0:ℂ) (3/2) := by
  have ha := (raw_regular g.data (ball_subset_ball g.fits hu) g.angle.1
    (z := z) ((g.free u hu).trans_le (hS.height z hz))).1
  obtain ⟨hb,hc,hd,_⟩ := hS.safe _ hu _ hz
  have hh : ∀ᶠ p : ℂ × ℂ in 𝓝 (u,raw n v u z),
      ready n l m C δ Y p.1 p.2 ∧
      ‖RootPetal.clock n m C δ Y p.1 p.2‖ < R+1 ∧
      printMark n m C δ Y p.1 p.2 ∈ ball (0:ℂ) (3/2) := by
    refine (ready_near g.data hb).and (Eventually.and ?_ ?_)
    · exact (g.data.clock_analytic hb).continuousAt.norm.eventually_lt continuousAt_const
        (hc.trans_lt (lt_add_one R))
    exact (g.data.mark_analytic hb).continuousAt.eventually (isOpen_ball.eventually_mem hd)
  exact ⟨ha,(continuousAt_fst.prodMk_nhds ha).eventually hh⟩


theorem physical (g : Frame n l m M C δ Y G v h ρ K D R)
    (hS : Window n l m C δ Y G v h ρ K D R S) :
    Family (fullReturn n) (factor n) (ball (-1:ℂ) ρ) S (raw n v) := by
  have hh {p z : ℂ} (hp : p ∈ ball (-1:ℂ) ρ) (hz : z ∈ S) :=
    raw_near g.data (ball_subset_ball g.fits hp) ((g.free p hp).trans_le (hS.height z hz))
  constructor
  · intro p hp z hz
    exact (hh hp hz).mono fun _ hr => raw_regular g.data hr.1 g.angle.1 hr.2
  intro p hp z hz _
  filter_upwards [hh hp hz] with r hr
  rw [factor,ofReal_pow,ofReal_ofNat]
  exact clock g.angle hr.2

end LeanLibrary.ProjectedBand
