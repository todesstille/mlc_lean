module

public import LeanLibrary.ComplexDynamics.CriticalShot.Uniform

/-! CriticalShot — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalShot

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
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


open LeanLibrary.MovingPhase
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

def shot (h : ℂ → ℂ) (m : ℕ) (t : ℂ) :=
  reciprocal h (orbit h (angle m t) m)

/-- Take the phase in any bounded part of the far left half-plane.
No dependence on the particular sequence of maps or phases. -/
theorem phase_estimate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, ∀ h ∈ baseClass,
    ∀ t : ℂ, t.re ≤ -C → ‖t‖ ≤ T →
    Input h (angle m t) ∧ orbit h (angle m t) m ∈ localDisk ∧
      ‖shot h m t - t‖ ≤ C + ‖t‖ / 10^6 := by
  obtain ⟨C,hC,N,hN⟩ := critical_shot
  refine ⟨C+1,by linarith,?_⟩
  intro T
  obtain ⟨d,hd,hd'⟩ := uniform_projection (C+T/10^6+T) one_pos
  filter_upwards [eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max d⁻¹ T))] with m hm hm'
  intro h hh t ht ht'
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm'
  have hi : |t.im| ≤ (m:ℝ)-t.re := by linarith [abs_im_le_norm t]
  have ha := (admissible hd hm₁ (by linarith : t.re ≤ 0) hi).1
  obtain ⟨p,hp,v,he,hv⟩ := hN m hm h hh t (by linarith) hi
  have hb : ‖v‖ ≤ C+T/10^6+T := by linarith [norm_le_norm_sub_add v t]
  have hu := hd' h _ v p (show ‖angle m t‖ < d by simpa [mem_ball] using ha).le hb
  refine ⟨p,hp,?_⟩
  rw [shot,he]
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (reciprocal h (tau (angle m t) (fixedPt h (angle m t)) v)) v t]

theorem far_disk :
    ∀ᶠ s : ℝ in atTop, 0 < s ∧ ∀ᶠ m : ℕ in atTop,
    ∀ h ∈ baseClass, ∀ t ∈ closedBall (-(s:ℂ)) (s/2),
    Input h (angle m t) ∧ orbit h (angle m t) m ∈ localDisk ∧
    orbit h (angle m t) m ≠ 0 ∧ ‖shot h m t - t‖ ≤ s/10^4 := by
  obtain ⟨C,hC,h⟩ := phase_estimate
  filter_upwards [eventually_ge_atTop (10^5*C)] with s hs
  have hs' : 0 < s := by linarith
  refine ⟨hs',?_⟩
  filter_upwards [h (2*s)] with m hm
  intro f hf t ht
  obtain ⟨hx,_,hl,hu⟩ := disk hs' ht
  obtain ⟨p,hp,he⟩ := hm f hf t (by linarith) hu
  refine ⟨p,hp,?_,by linarith⟩
  intro hz
  simp only [shot,hz,reciprocal,mul_zero,inv_zero,neg_zero,zero_sub,norm_neg] at he
  linarith

end LeanLibrary.CriticalShot
