module

public import LeanLibrary.ComplexDynamics.InletParentRay.Hit

/-! InletParentRay — Early. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletParentRay

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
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

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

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

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

open LeanLibrary.InletReversal

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

open LeanLibrary.InletRayIdentity

open LeanLibrary.PrimaryFlightWindow
variable {W₀ : ℂ → ℝ → ℂ}

/-- The selected incoming logarithm may extend one unit further
right than the outgoing one. One additional physical step suffices. -/
theorem early (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hs : s ∈ disc D) (hw : w ∈ inlet K D)
    (ha : w = readout G (phase e k s) (input n m M C δ Y (phase e k s))) :
    let a := detune e k s
    let c := plane n (phase e k s)
    ∃ d ≤ n+1, (quadraticMap c)^[d] (inletPoint n Y G a w) =
      (quadraticMap c)^[m+M*(n+1)] c := by
  intro a c
  have hu : phase e k s ∈ ball (-1:ℂ) ρ := centered.mpr (b.offset he hk hs)
  obtain ⟨⟨z,hz,_,he₁⟩,_⟩ := g.x _ hu
  have hf := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  obtain ⟨_,hl,hr,ht⟩ := incomingLog_spec (launch_spec b hw hf).1
  let y := incomingLog (launch G a w)
  have heq : turn (z+(↑(1:ℕ):ℂ)) = turn y := by
    rw [turn_shift,← printed g.data hz he₁]
    unfold y a
    rw [ht,ha]
    change input _ _ _ _ _ _ _ = transit (base G (detune e k s))
      (transit (base G (detune e k s)) (criticalValue*input n m M C δ Y (phase e k s))) /
      criticalValue
    rw [transit_involution hf,mul_div_cancel_left₀ _ cv_ne]
  change 1 < y.re at hl
  change y.re < 3 at hr
  obtain ⟨i,hi⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  change kappa*(z+(↑(1:ℕ):ℂ)) = kappa*y + (i:ℂ)*kappa at hi
  rw [mul_comm (i:ℂ),← mul_add] at hi
  have ha' := mul_left_cancel₀ kappa_size.2.2 hi
  have hb := congrArg Complex.re ha'
  rw [Complex.add_re,Complex.natCast_re,Complex.add_re,Complex.intCast_re,Nat.cast_one] at hb
  have hh : (-1:ℤ) < i := by
    exact_mod_cast (show (-1:ℝ) < i by linarith [hz.2.1])
  have hk' : y+(i.toNat:ℂ) = z+(↑(1:ℕ):ℂ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),← ha']
  have hx := congrArg Complex.re hk'
  rw [Complex.add_re,Complex.natCast_re,Complex.add_re,Complex.natCast_re,Nat.cast_one] at hx
  have h₀ := (g.data.width_bound hz.1).1
  have h₁ := hz.2.2
  have hd : i.toNat ≤ n+1 := by
    exact_mod_cast (show (i.toNat:ℝ) ≤ n+1 by linarith [g.positive])
  refine ⟨i.toNat,hd,?_⟩
  have hy : y ∈ OrbitComparison.band (width n C (phase e k s)+1) :=
    ⟨hl.le,by linarith [Nat.cast_nonneg (α := ℝ) i.toNat]⟩
  have hz' : z ∈ OrbitComparison.band (width n C (phase e k s)+1) :=
    ⟨hz.2.1.le,by linarith⟩
  have hstep : (quadraticMap c)^[i.toNat] (inletPoint n Y G a w) =
      (quadraticMap c)^[1] (row n Y (phase e k s) z) := by
    exact (walk (g.data.panel hz.1) hy (n := i.toNat) (by linarith)).trans
      ((congrArg (physicalPoint _ _) hk').trans
        (walk (g.data.panel hz.1) hz' (n := 1) (by push_cast;linarith)).symm)
  rw [hstep,he₁]
  change (quadraticMap c)^[1] ((quadraticMap c)^[m] ((quadraticMap c)^[M*(n+1)] 0)) = _
  rw [← iterate_add_apply,← iterate_add_apply,add_assoc,add_comm 1,iterate_add_apply,iterate_one]
  simp [quadraticMap]

end LeanLibrary.InletParentRay
