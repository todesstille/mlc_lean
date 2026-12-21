module

public import LeanLibrary.ComplexDynamics.FlightClock.Law

/-! FlightClock — Motion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightClock

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.TurnQuotient
variable {F : ℕ → ℝ → ℂ → ℂ}

def problem (n m M : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) (v e : ℂ) :=
  equation (base G) (scaled (input n m M C δ Y)) (scaledEnd (output n m C δ Y v)) e

def step (D : ℝ) (e : ℂ) (F : ℕ → ℝ → ℂ → ℂ) (k : ℕ) (t : ℝ) :=
  phaseOf (sol D e F k t)

def height (n : ℕ) (D : ℝ) (e : ℂ) (F : ℕ → ℝ → ℂ → ℂ) (k : ℕ) (t : ℝ) :=
  parameterHeight (plane n (step D e F k t))

theorem motion (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hk : N ≤ k) (ht : t ∈ interval n h) :
    step D e F k t ∈ ball (-1:ℂ) ρ ∧
    crosses G (step D e F k t) (input n m M C δ Y (step D e F k t))
      (output n m C δ Y v (step D e F k t) t) k := by
  subst F
  have hm := g.ports.markings g.data g.fits
  obtain ⟨hs,hz⟩ := ((hm.chain b he).estimates k hk).read ht
  have hu := b.offset he hk hs
  refine ⟨centered.mpr hu,?_⟩
  exact crossing (show arrives (base G) (scaled (input n m M C δ Y))
    (scaledEnd (output n m C δ Y v)) (sol D e (problem n m M C δ Y G v e) k t) k t from
    ⟨(hm.passage b he hk hs ht).1,(ReciprocalFlight.hit (hm.base _ hu)).mp hz⟩)

theorem graph (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (hk : N ≤ k) :
    ContinuousOn (fun t => plane n (step D e F k t)) (interval n h) := by
  intro t ht
  have hu := (motion g b he hf hk ht).1
  subst F
  have hh := ((g.ports.markings g.data g.fits).chain b he).estimates k hk
  have hp := g.data.parameter (ball_subset_ball g.fits hu)
  exact hp.continuousAt.comp_continuousWithinAt
    ((regular_phase _).continuousAt.comp_continuousWithinAt
      ((regular hh.pos (hh.read ht).1 k e).continuousAt.comp_continuousWithinAt
        (hh.continuous _ ht)))

theorem exact_height (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) (r : ℕ) (ht : t ∈ interval n h) :
    2^(r*(n+1)) * height n D e F (N+r) t * h = height n D e F N h * t := by
  refine law (f := height n D e F) g.ht (fun k hk =>
    continuous_parameter_height.comp_continuousOn (graph g b he hf hk)) ?_ ?_ r ht
  · intro k hk t ht
    obtain ⟨hu,hc⟩ := motion g b he hf hk ht
    exact dyadic g hu ht hc
  intro k hk
  have hh : Chain D N (interval n h) h (2^(n+1)*h) F := hf.symm ▸
    ((g.ports.markings g.data g.fits).chain b he)
  rw [height,height,step,step,hh.adjacent hk]

end LeanLibrary.FlightClock
