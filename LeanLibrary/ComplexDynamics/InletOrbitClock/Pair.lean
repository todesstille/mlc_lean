module

public import LeanLibrary.ComplexDynamics.InletOrbitClock.Route

/-! InletOrbitClock — Pair. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletOrbitClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

open LeanLibrary.TerminalTimeLimit

open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.SuccessiveCharts LeanLibrary.ParameterHeight LeanLibrary.SatelliteReadback
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SatelliteResidue LeanLibrary.TransitWindow

open LeanLibrary.TerminalHeightTransfer

open LeanLibrary.ForwardSatelliteTime LeanLibrary.FullTurnLift
open LeanLibrary.RepellingFatou LeanLibrary.ReciprocalFlight LeanLibrary.InfinityJet
variable {y : ℂ} {S T : Set ℂ}

open LeanLibrary.LavaursFibers

def inletPoint (n : ℕ) (Y G : ℂ → ℂ → ℂ) (a w : ℂ) :=
  row n Y (phaseOf a) (incomingLog (launch G a w))
def outletPoint (n : ℕ) (Y G : ℂ → ℂ → ℂ) (k : ℕ) (a w : ℂ) :=
  row n Y (phaseOf a) (ReturningHalfPlane.sheet (route G k a w / criticalValue))

variable {v : ℂ} {a₀ b₀ : ℂ → ℂ}
variable (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
  (he : e = 1 ∨ e = -1) (hk : N ≤ k)
include g b he hk

theorem signs (hs : s ∈ disc D) (hw : w ∈ inlet K D) :
    let a := detune e k s
    0 < (launch G a w).re ∧ (route G k a w / criticalValue).re < 0 := by
  intro a
  have h₀ := g.ports.markings g.data g.fits
  have hh : 0 < (route G k a w).re := (travel h₀ b he hk hs hw).2
  refine ⟨(launch_spec b hw (h₀.base _ (b.offset he hk hs))).1,?_⟩
  have hx : criticalValue*(route G k a w / criticalValue) = route G k a w := mul_div_cancel₀ _ cv_ne
  have hg := congrArg Complex.re hx
  rw [mul_re] at hg
  norm_num [criticalValue] at hg ⊢
  linarith

theorem regular_pair {p : ℂ} (ha : AnalyticAt ℂ a₀ p) (h₁ : a₀ p = detune e k s)
    (hb : AnalyticAt ℂ b₀ p) (hs : s ∈ disc D) (hw : b₀ p ∈ inlet K D) :
    AnalyticAt ℂ (fun z => inletPoint n Y G (a₀ z) (b₀ z)) p ∧
    AnalyticAt ℂ (fun z => outletPoint n Y G k (a₀ z) (b₀ z)) p := by
  have hm := analytic_route (g.ports.markings g.data g.fits) b he hk ha h₁ hb hs hw
  have hs' := signs g b he hk hs hw
  rw [← h₁] at hs'
  have hu : phaseOf (a₀ p) ∈ ball (-1:ℂ) δ := ball_subset_ball g.fits
    (centered.mpr (h₁ ▸ b.offset he hk hs))
  have hr : 3 < (n:ℝ)-C := by linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨hl,hx,hx',_⟩ := incomingLog_spec hs'.1
  obtain ⟨hy,hy',_⟩ := read_sheet hs'.2
  have ho := (regular_phase _).comp ha
  have hi : AnalyticAt ℂ (fun z => launch G (a₀ z) (b₀ z)) p :=
    (hm 0 (Nat.zero_le _)).div_const
  have hi' := hl.comp (f := fun z => launch G (a₀ z) (b₀ z)) hi
  have hh := OrbitClockIdentity.along g.data.sheet ho hi' ⟨hu,hx,hx'.trans hr⟩
  have ht := (regular_sheet hs'.2).comp (f := fun z => route G k (a₀ z) (b₀ z) / criticalValue)
    ((hm k le_rfl).div_const)
  have hg := OrbitClockIdentity.along g.data.sheet ho ht ⟨hu,hy,hy'.trans (by linarith)⟩
  exact ⟨hh,hg⟩

theorem arrival (hs : s ∈ disc D) (hw : w ∈ inlet K D) :
    let a := detune e k s
    ∃ i : ℕ, (quadraticMap (plane n (phaseOf a)))^[i] (inletPoint n Y G a w) =
        outletPoint n Y G k a w := by
  intro a
  have hu : phaseOf a ∈ ball (-1:ℂ) δ := ball_subset_ball g.fits (centered.mpr (b.offset he hk hs))
  have hl : 3+(l:ℝ) ≤ width n C (phaseOf a)+1 := by
    linarith [g.room,g.positive,g.norm,Nat.cast_nonneg (α := ℝ) m,(g.data.width_bound hu).1]
  obtain ⟨hi,ho⟩ := signs g b he hk hs hw
  obtain ⟨_,hx,hx',hu'⟩ := incomingLog_spec hi
  obtain ⟨hy,hy',hv⟩ := read_sheet ho
  have hr : Reading n l C Y (phaseOf a) (inletPoint n Y G a w) (incomingLog (launch G a w)) := by
    refine ⟨0,by simpa using hx.le,?_,by simp [inletPoint,row]⟩
    simp only [Nat.cast_zero,add_zero]
    linarith
  obtain ⟨y,h₁,h₂,hh,i,hg⟩ := through g.data hu (by linarith) hr (b.pos.trans_le hk)
    (fun j hj => by
      have hh := (travel (g.ports.markings g.data g.fits) b he hk hs hw).1 j hj.le
      rw [physical,norm_mul,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue],
        LeanLibrary.QuantitativeInverse.radius] at hh
      rw [hu',mem_ball_zero_iff]
      linarith)
  rw [hu'] at hh
  have hf := hv
  conv at hf => rhs; rw [physical,mul_div_cancel_left₀ _ cv_ne]
  have hid := ForwardSatelliteTime.unique h₁ h₂ hy hy' (hh.symm.trans hf.symm)
  exact ⟨i,hg.trans (congrArg (row n Y (phaseOf a)) hid)⟩

end LeanLibrary.InletOrbitClock
