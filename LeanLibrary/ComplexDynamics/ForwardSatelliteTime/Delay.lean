module

public import LeanLibrary.ComplexDynamics.ForwardSatelliteTime.Time

/-! ForwardSatelliteTime — Delay. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardSatelliteTime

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

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

/-- The selected representative 1 < Re w < 2 can be advanced
to any other reading in the gate with the same projection. -/
theorem delay (d : Data n l C δ Y G) (hz : z ∈ gate n C δ u)
    (hl : 1 < w.re) (hr : w.re < 2) (he : turn z = turn w) :
    ∃ j : ℕ, w+j = z ∧ (quadraticMap (plane n u))^[j] (row n Y u w) = row n Y u z := by
  obtain ⟨i,hi⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  change kappa*z = kappa*w + (i:ℂ)*kappa at hi
  rw [mul_comm (i:ℂ),← mul_add] at hi
  have ha := mul_left_cancel₀ kappa_size.2.2 hi
  have hb := congrArg Complex.re ha
  rw [Complex.add_re,Complex.intCast_re] at hb
  have hh : (-1:ℤ) < i := by
    exact_mod_cast (show (-1:ℝ) < i by linarith [hz.2.1])
  have hk : w+(i.toNat:ℂ) = z := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),← ha]
  have hx := congrArg Complex.re hk
  rw [Complex.add_re,Complex.natCast_re] at hx
  have h₀ := (d.width_bound hz.1).1
  have h₁ := hz.2.2
  have h₂ : w.re+i.toNat ≤ width n C u+1 := by linarith
  refine ⟨i.toNat,hk,?_⟩
  have hw : w ∈ OrbitComparison.band (width n C u+1) :=
    ⟨hl.le,by linarith [Nat.cast_nonneg (α := ℝ) i.toNat]⟩
  rw [plane,row,walk (d.panel hz.1) hw h₂,hk]

theorem at_solution (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hk : N ≤ k)
    (ht : t ∈ interval n h) :
    let s := root D (F k) t
    let a := phase e k s
    let y := finalPoint n m M C δ Y G e k s
    s ∈ disc D ∧ ∃ j : ℕ, (j:ℝ) < R+m ∧
      (quadraticMap (plane n a))^[j] y = (quadraticMap (plane n a))^[m] (goal n v a t) := by
  intro s a y
  have hc : Chain D N (interval n h) h (2^(n+1)*h) F := by
    rw [hf]
    exact (g.ports.markings g.data g.fits).chain b he
  have hs : s ∈ disc D := ((hc.estimates _ hk).read ht).1
  obtain ⟨hu,hg⟩ := FlightClock.motion g b he hf hk ht
  have ha : a ∈ ball (-1:ℂ) ρ := hu
  let w := mark n m M C δ Y G e k s
  have hw : turn w = output n m C δ Y v a t :=
    (read_sheet (negative (g.ports.markings g.data g.fits) b he hk hs)).2.2.trans hg.2
  obtain ⟨hl,hr,_⟩ := (aligned g b he hk).2.2 s hs
  obtain ⟨⟨z,hz,_,hy⟩,hb,_⟩ := g.y _ ha t ht
  have hh : turn z = turn w := (printed g.data hz hy).symm.trans hw.symm
  obtain ⟨j,hj,hj'⟩ := delay g.data hz hl hr hh
  refine ⟨hs,j,?_,hj'.trans hy⟩
  have hx := congrArg Complex.re hj
  rw [Complex.add_re,Complex.natCast_re] at hx
  have hd := (re_le_norm _).trans hb
  rw [g.data.value hz hy,Complex.sub_re,Complex.natCast_re] at hd
  linarith

end LeanLibrary.ForwardSatelliteTime
