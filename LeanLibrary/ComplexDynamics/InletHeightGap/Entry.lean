module

public import LeanLibrary.ComplexDynamics.InletHeightGap.Delay

/-! InletHeightGap — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletHeightGap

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

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

variable {V₀ : ℕ → ℂ}

/-- The analytic entrance condition is open on the limiting basin.
The delay m is chosen from the limiting point, before taking i large. -/
theorem enter (b : Run d p l C δ P Q) (hC : 0 < C) (hZ : Reference Qzero Z)
    (hx : x ∈ basin) (hv : Tendsto V₀ atTop (𝓝 x))
    (ht : time (MarkedProjection.mark x) ∈ interior (inlet K M)) (L : ℝ) :
    ∀ᶠ i in atTop, ∃ z, Reading (d i) l C (P i) (p i) (V₀ i) z ∧
      z.re + L ≤ (d i:ℝ)+1 ∧ readout (Q i) (p i) (turn z) ∈ inlet K M := by
  obtain ⟨m,hm⟩ := (common_entry hZ.toParametrization isCompact_singleton
    (singleton_subset_iff.mpr hx)).exists
  obtain ⟨hz,he⟩ := hm x (mem_singleton x)
  let W := fun i => clock (d i) m C δ (P i) (p i) (V₀ i)
  have hc : Tendsto W atTop (𝓝 (coord x)) := (b.clock_limit hZ hz he).eval tendsto_id hv
  have hh : Tendsto (fun i => turn (W i)) atTop (𝓝 (MarkedProjection.mark x)) :=
    (turn_jet.1 _ trivial).continuousAt.tendsto.comp hc
  have hu : Tendsto (fun i => readout (Q i) (p i) (turn (W i))) atTop
      (𝓝 (time (MarkedProjection.mark x))) := by
    have hn : limitCoeff * MarkedProjection.mark x ≠ 0 :=
      mul_ne_zero HornReciprocal.unit (turns_nz _)
    apply (((scale_limit b hC).mul hh).inv₀ hn).neg.congr
    intro i
    exact (readout_eq _ _ _).symm
  have ha : Tendsto (fun i => (i,V₀ i)) atTop (AnalyticMotion.along x) :=
    tendsto_id.prodMk hv
  have hr := ha.eventually (b.entry hZ hz he (S := univ) univ_mem)
  have hb : ∀ᶠ i in atTop, (W i).re + L < (coord x).re + L + 1 :=
    ((Complex.continuous_re.continuousAt.tendsto.comp hc).add_const L).eventually
      (gt_mem_nhds (by linarith))
  filter_upwards [hr,hb,b.data,hu.eventually (mem_interior_iff_mem_nhds.mp ht),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp b.large).eventually
      (eventually_ge_atTop ((coord x).re + L))] with i hi hb' hd ht' hl
  change (coord x).re + L ≤ (d i:ℝ) at hl
  exact ⟨W i,hd.read hi.1,by linarith,ht'⟩

end LeanLibrary.InletHeightGap
