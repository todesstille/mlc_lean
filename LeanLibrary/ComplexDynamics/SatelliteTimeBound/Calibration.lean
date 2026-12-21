module

public import LeanLibrary.ComplexDynamics.SatelliteTimeBound.Uniform

/-! SatelliteTimeBound — Calibration. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteTimeBound

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

theorem match_height (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hk : N ≤ k) :
    let w := root D (F k) h
    let a := phase e k w
    let H := potential (plane n a) (finalPoint n m M C δ Y G e k w)
    w ∈ disc D ∧ h ≤ 2^(n+1)*H ∧ H ≤ 2^(n+1)*h := by
  intro w a H
  have ht : h ∈ interval n h := left_mem_Icc.mpr (order n g.ht)
  have hc : Chain D N (interval n h) h (2^(n+1)*h) F := by
    rw [hf]
    exact (g.ports.markings g.data g.fits).chain b he
  have hw : w ∈ disc D := ((hc.estimates _ hk).read ht).1
  obtain ⟨hu,hg⟩ := FlightClock.motion g b he hf hk ht
  have ha : a ∈ ball (-1:ℂ) ρ := hu
  let z := mark n m M C δ Y G e k w
  have hz : z.re > 1 ∧ z.re < 2 := by
    have hh := (aligned g b he hk).2.2 _ hw
    exact ⟨hh.1,hh.2.1⟩
  have hl := g.data.width_bound (ball_subset_ball g.fits ha)
  have hr : Reading n l C Y a (row n Y a z) z := by
    refine ⟨0,by simpa using hz.1.le,?_,by simp [row]⟩
    simp only [Nat.cast_zero,add_zero]
    linarith [hz.2,g.positive,g.room,g.norm,Nat.cast_nonneg (α := ℝ) m]
  have hy := g.y _ ha h ht
  have ht' : turn z = output n m C δ Y v a h :=
    (read_sheet (negative (g.ports.markings g.data g.fits) b he hk hw)).2.2.trans hg.2
  have ha' := ball_subset_ball g.fits ha
  have hx := abs_le.mp ((abs_re_le_norm _).trans hy.2.1)
  have hh : potential (plane n a) (goal n v a h) = h :=
    upper_height g.angle.1 (g.free _ ha)
  have hp := g.positive
  have hn := g.room
  have hm := Nat.cast_nonneg (α := ℝ) m
  have h₀ := Nat.cast_nonneg (α := ℝ) l
  have h₁ := hz.1
  have h₂ := hz.2
  refine ⟨hw,?_,?_⟩
  · have hs := (FullTurnLift.equal g.data ha' hr (g.data.read hy.1) ht').height
      (M := n+1) (by push_cast;linarith [g.norm])
    rwa [hh] at hs
  have hs := (FullTurnLift.equal g.data ha' (g.data.read hy.1) hr ht'.symm).height
    (M := n+1) (by push_cast;linarith [g.norm])
  rwa [hh] at hs

end LeanLibrary.SatelliteTimeBound
