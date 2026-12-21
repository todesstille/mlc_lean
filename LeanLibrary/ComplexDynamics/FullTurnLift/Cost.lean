module

public import LeanLibrary.ComplexDynamics.ScaledHornProjection.Result

/-! Lift a complete finite projected flight without choosing continuous sheets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullTurnLift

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
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.ScaledHornProjection

open LeanLibrary.RayClock LeanLibrary.TerminalParameters
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
variable {i j k : ℕ} {y v : ℂ}

open LeanLibrary.ReturnHeights

theorem left_sheet (hv : v ≠ 0) : ∃ t, 1 ≤ t.re ∧ t.re ≤ 2 ∧ turn t = v := by
  let b := sheet v
  let j : ℤ := 1-⌊b.re⌋
  refine ⟨b+j,?_,?_,?_⟩
  · rw [add_re,intCast_re];unfold j;push_cast;linarith [Int.floor_le b.re]
  · rw [add_re,intCast_re];unfold j;push_cast;linarith [Int.lt_floor_add_one b.re]
  have hi : turn j = 1 := Complex.exp_eq_one_iff.mpr ⟨j,mul_comm _ _⟩
  rw [add_turn,hi,mul_one]
  exact projects hv

/-- The two inequalities telescope in signed time, even when individual
delays for successive lifted marks use different representatives. -/
def Cost (c x z y w : ℂ) (B : ℝ) (l k : ℕ) :=
  ∃ i j : ℕ, k*(B-1) ≤ z.re+i-(w.re+j) ∧ z.re+i-(w.re+j) ≤ k*(B+l) ∧
    (quadraticMap c)^[i] x = (quadraticMap c)^[j] y

theorem Cost.add {c b t : ℂ} {B : ℝ}
    (h : Cost c x z y w B l i) (g : Cost c y w b t B l j) : Cost c x z b t B l (i+j) := by
  obtain ⟨p,q,hp,hq,h₁⟩ := h
  obtain ⟨r,s,hr,hs,h₂⟩ := g
  refine ⟨r+p,q+s,by push_cast;linarith,by push_cast;linarith,?_⟩
  rw [iterate_add_apply,h₁,← iterate_add_apply,add_comm r,iterate_add_apply,h₂,iterate_add_apply]

abbrev Reading (n l : ℕ) (C : ℝ) (Y : ℂ → ℂ → ℂ) (u x z : ℂ) :=
  reads (angle n u) (Y u) (width n C u) l x z

end LeanLibrary.FullTurnLift
