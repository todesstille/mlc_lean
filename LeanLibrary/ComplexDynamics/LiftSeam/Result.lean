module

public import LeanLibrary.ComplexDynamics.LiftSeam.Motion

/-! Uniform fundamental strips for near-parabolic lifts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSeam

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {r X : ℝ} {H : ℂ → ℂ → ℂ} {A : ℂ → ℂ} {U : Set ℂ}

/-- This records local conjugacy, before continuation or critical normalization. -/
structure Chart (h : ℂ → ℂ) (a : ℂ) (D X ρ : ℝ) : Prop where
  fundamental : Fundamental (liftMap h a) (solution (liftMap h a) X) X ρ
  safe : MapsTo (solution (liftMap h a) X) strip (theta a D)
  analytic : AnalyticOnNhd ℂ (plane h a X) strip
  univalent : InjOn (plane h a X) strip
  avoids : MapsTo (plane h a X) strip (punctures (fixedPt h a))
  translates : ∀ z ∈ seam, plane h a X (z+1) = twist h (turn a) (plane h a X z)

theorem Window.spaced (b : Window D r R ε ρ) (hs : sector a)
    (hx : R ≤ |X|) (hu : 2 * |X| ≤ |a⁻¹.re|) : Spaced a D X :=
  ⟨hs,b.size.le,b.offset.trans hx,hu⟩

theorem Window.chart (b : Window D r R ε ρ) (hh : h ∈ baseClass) (ha : a ∈ ball (0:ℂ) r)
    (hs : sector a) (hx : R ≤ |X|) (hu : 2 * |X| ≤ |a⁻¹.re|) : Chart h a D X ρ := by
  have he := b.provides h hh a ha hs.1
  have ht := b.spaced hs hx hu
  have hf := ht.fundamental he.uniform b.step.le b.budget b.slope
  obtain ⟨hl,hi,hv⟩ := ht.descend hf b.slope he.distinct
  exact ⟨hf,ht.lands hf b.slope,hl,hi,hv,fun _ hz => ht.equation he.lift hf b.slope hz⟩

theorem Window.variation (b : Window D r R ε ρ)
    (ho : IsOpen U) (hc : AnalyticOnNhd ℂ A U)
    (hj : AnalyticOnNhd ℂ (uncurry H) (U ×ˢ ball 0 (1/2)))
    (hb : ∀ p ∈ U, H p ∈ baseClass) (ha : MapsTo A U (ball (0:ℂ) r))
    (hs : ∀ p ∈ U, sector (A p)) (hx : R ≤ |X|) (hu : ∀ p ∈ U, 2 * |X| ≤ |(A p)⁻¹.re|)
    (hz : z ∈ strip) :
    AnalyticOnNhd ℂ (fun p => solution (liftMap (H p) (A p)) X z) U ∧
    AnalyticOnNhd ℂ (fun p => plane (H p) (A p) X z) U := by
  have hm : Motion H A U D ε :=
    ⟨ho,hc,hj,fun p hp => b.provides _ (hb p hp) _ (ha hp) (hs p hp).1⟩
  exact hm.variation (fun p hp => b.spaced (hs p hp) hx (hu p hp)) b.step.le b.budget b.slope hz

theorem uniform_charts (hp : 0 < ρ) (hr : ρ ≤ 1/32) :
    ∃ D r R ε : ℝ, Window D r R ε ρ ∧
      ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) r, sector a → Chart h a D R ρ ∧ Chart h a D (-R) ρ := by
  obtain ⟨D,r,R,ε,b⟩ := uniform_window hp hr
  have hR : 0 < R := by linarith [b.offset,b.size]
  refine ⟨D,r,R,ε,b,fun h hh a ha hs => ?_⟩
  have he := b.space a ha hs
  exact ⟨b.chart hh ha hs (le_abs_self _) (by rwa [abs_of_pos hR]),
    b.chart hh ha hs (by rw [abs_neg]; exact le_abs_self _) (by rwa [abs_neg,abs_of_pos hR])⟩

end LeanLibrary.LiftSeam
