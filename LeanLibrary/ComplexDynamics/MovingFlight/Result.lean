module

public import LeanLibrary.ComplexDynamics.MovingFlight.Motion

/-! Holomorphic selection of the unique start of a fixed flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFlight

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.MarkedAtlas LeanLibrary.MovingMark
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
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

variable {F G h₀ : ℂ → ℂ → ℂ} {A y₀ : ℂ → ℂ} {p q : ℂ} {D₀ r₀ R₀ η : ℝ}
variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

open LeanLibrary.MovingFixedPoint

variable (m₀ : Moving F A S D₀ r₀ R₀ η ρ D R N)
include m₀

theorem flight_start {Z : ℂ → ℂ} (hp : p ∈ S) (hy : AnalyticAt ℂ y₀ p)
    (hb : ∀ᶠ q in 𝓝 p, Bridge (F q) (A q) D (seed F A R q) N n (y₀ q) (Z q)) :
    AnalyticAt ℂ Z p := by
  have he := (origin_sheet m₀).along hy ⟨hp,hb.self_of_nhds.left⟩
  have ha := (m₀.angle _ hp).inv (m₀.sectorial p hp).1
  apply (final_sheet m₀ n).inverse (he.fun_add ha)
  filter_upwards [m₀.domain.mem_nhds hp,hb] with q hq hq'
  exact ⟨⟨hq,BridgeMotion.reach hq'⟩,hq'.flight.end_eq⟩

theorem moving_angle (s : ℂ) : AnalyticOnNhd ℂ (fun q => angle (F q) (A q) s) S := by
  intro p hp
  unfold angle
  by_cases hs : s = 1
  · simp only [hs,ite_true]
    exact (m₀.angle p hp).inv (m₀.sectorial p hp).1
  simp only [hs,ite_false]
  have hi := (passage m₀ hp).control.input
  have ht := AbelSeam.turn_ne (by linarith [(abs_le.mp (abs_re_le_norm (A p))).1,hi.small])
    (by linarith [Complex.re_le_norm (A p),hi.small]) hi.nonzero
  have hn : beta (F p) (A p) ≠ 0 := by
    intro he
    have hu := turn_of_beta hi.base hi.window_mem kappa_size.2.2
    rw [he,turn_jet.2.1] at hu
    exact (simple_pair hi.base hi.window_mem ht).2.2 hu.symm
  have hv := (motion m₀).varies
  have hm := mult_analytic hv p hp
  have hc : mult F (turn ∘ A) p ∈ slitPlane := second_slit hi.base hi.window_mem
  have hh : AnalyticAt ℂ (fun q => beta (F q) (A q)) p :=
    (hm.clog hc).div analyticAt_const kappa_size.2.2
  exact hh.inv hn

/-- For a fixed sample it suffices to realize its flight locally. Different
parameters can use different auxiliary strip lengths outside this disk. -/
theorem analytic_sample {Z : ℂ → ℂ}
    (hy : ∀ q ∈ S, Mark (F q) (A q) (coordinates F A R N q) N J (y₀ q))
    (hb : ∀ p ∈ S, ∃ z, Bridge (F p) (A p) D (seed F A R p) N n (w+y₀ p) z ∧
      turn (angle (F p) (A p) s) * Z p = criticalValue * cylinder s (z-y₀ p)) :
    AnalyticOnNhd ℂ Z S := by
  choose! X hx he using hb
  intro p hp
  have ha := moving_angle m₀ s p hp
  have ht := m₀.mark hy p hp
  have hu : AnalyticAt ℂ X p := flight_start m₀ hp (analyticAt_const.fun_add ht)
    ((m₀.domain.eventually_mem hp).mono fun q hq => hx q hq)
  have hc : AnalyticAt ℂ (fun q => cylinder s (X q-y₀ q)) p :=
    analytic_cylinder.comp (hu.fun_sub ht)
  have hd := (turn_jet.1 _ (mem_univ _)).comp ha
  have hv := (analyticAt_const (v := criticalValue) |>.fun_mul hc).div hd
    (Complex.exp_ne_zero _)
  apply hv.congr
  filter_upwards [m₀.domain.mem_nhds hp] with q hq
  exact (div_eq_iff (Complex.exp_ne_zero _)).mpr ((he q hq).symm.trans (mul_comm _ _))

end LeanLibrary.MovingFlight
