module

public import LeanLibrary.ComplexDynamics.PanelDisplacement.Result

/-! Calibration by the unwrapped flight at both ends of a marked atlas. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCalibration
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

theorem unique_entry (p : Full h V a s U B l E) (hw : w ∈ cell s i)
    (hz : z ∈ innerBand B) (hf : (twist h (turn a))^[l] (U z) = U w)
    (he : cylinder s (E i w) = cylinder s z) : E i w = z := by
  have hh (m : ℕ) (hm : w = w+m) : (m:ℂ) = 0 := by
    exact (add_left_cancel (show w+(m:ℂ) = w+0 by rw [← hm,add_zero]))
  rcases (AlignedReturn.cylinder_eq p.sign).mp he with ⟨m,hm⟩|⟨m,hm⟩
  · have eq := time_shift p.normal hw.1 hw.1 (p.patch.range _ _ hw) hz
      (p.patch.returns _ _ hw) hf hm
    simpa [hh m eq] using hm
  · have eq := time_shift p.normal hw.1 hw.1 hz (p.patch.range _ _ hw)
      hf (p.patch.returns _ _ hw) hm
    simpa [hh m eq] using hm.symm

theorem sampled (q : Full h V a s U B l E)
    (g : Rotated s (angle h a s) (projection s E) φ)
    (f : Frame h V a U B r n H D W N t) (hm : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hs : Samples h a s n H D W N t φ) (hw : w ∈ cell s .a)
    (hc : panel s .a w ∈ collar) (hh : H+1 < s.re*w.im) :
    delay s (angle h a s) l E φ (projection s E .a w) =
      start h a D W N n (w+t) - (w+t) + n := by
  obtain ⟨R,ρ,ε,K,Z,m,p,hn,hv,d,u,win,b,hD,hk,hB,_,_,_,rfl⟩ := f
  have e : Room a t B r := ⟨u.large,by linarith [u.interior,Nat.cast_nonneg (α := ℝ) m]⟩
  have high := both_ends p hn hv win d e b hD hk hB hm ht
  have hi : threshold D n K ≤ |w.im| := by
    rw [← CylinderEnd.height q.sign w]
    exact le_trans (by linarith) (le_abs_self _)
  have hl : 3 ≤ a⁻¹.re-5003*(r+l) := by
    linarith [win.budget,tolerance_pos,Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨z,hz,hf⟩ := hs _ hw.1 hh hc
  have hpad := (entry_pad p hn win (sufficient b hw.1 hD hk hi).2 hm ht).1
  have hcyl : cylinder s (E .a w) = cylinder s (PhysicalFlight.entry h a D W N l t w) := by
    rw [hpad,PhysicalFlight.entry,start_eq p hn hz]
    have h₀ : cylinder s (E .a w) = cylinder s (z-t) :=
      mul_left_cancel₀ (by norm_num [criticalValue] : criticalValue ≠ 0)
        ((g.marked .a w hw hc).trans hf)
    rw [h₀]
    exact (AlignedReturn.cylinder_eq q.sign).mpr (Or.inr ⟨l-n,rfl⟩)
  rw [delay_eq q g hw hc,unique_entry q hw (high_inner hl (high.position _ hw.1 hi))
    (high.orbit _ hw.1 hi).last hcyl,hpad,PhysicalFlight.entry,Nat.cast_sub hm]
  ring

end LeanLibrary.PanelCalibration
