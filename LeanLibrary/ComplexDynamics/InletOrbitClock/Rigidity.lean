module

public import LeanLibrary.ComplexDynamics.TerminalHeightTransfer.Result

/-! An orbit clock valid simultaneously for a whole disk of entering marks. -/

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

/-- The iterate number is constant across both disks. Separate analyticity
suffices, even if a different exceptional index is proposed at each pair. -/
theorem rectangles (hs : IsPreconnected S) (hi : (interior S).Nonempty)
    (ht : IsPreconnected T) (hj : (interior T).Nonempty)
    {F : ℕ → ℂ → ℂ → ℂ} {H : ℂ → ℂ → ℂ}
    (hf : ∀ i w, w ∈ T → AnalyticOnNhd ℂ (fun s => F i s w) S)
    (hg : ∀ w ∈ T, AnalyticOnNhd ℂ (fun s => H s w) S)
    (hf' : ∀ i s, s ∈ S → AnalyticOnNhd ℂ (F i s) T)
    (hg' : ∀ s ∈ S, AnalyticOnNhd ℂ (H s) T)
    (h : ∀ s ∈ S, ∀ w ∈ T, ∃ i, F i s w = H s w) :
    ∃ i, ∀ s ∈ S, ∀ w ∈ T, F i s w = H s w := by
  by_contra! hn
  let A (i : ℕ) := {s | s ∈ S ∧ EqOn (F i s) (H s) T}
  have ha (i : ℕ) : (A i).Countable := by
    obtain ⟨x,hx,w,hw,he⟩ := hn i
    by_cases hp : (A i).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hp]
      exact countable_empty
    obtain ⟨y,hy,hy'⟩ := hp
    have hc : {s | s ∈ S ∧ F i s w - H s w = 0}.Countable := by
      apply isolated (f := fun s => F i s w - H s w) ((hf i w hw).sub (hg w hw)) hs _ 0
      by_contra! hh
      exact he (sub_eq_zero.mp ((hh x hx y hy).trans (sub_eq_zero.mpr (hy' hw))))
    apply Set.Countable.mono _ hc
    intro s hz
    exact ⟨hz.1,sub_eq_zero.mpr (hz.2 hw)⟩
  have hc : S.Countable := by
    refine (countable_iUnion ha).mono ?_
    intro s hS
    obtain ⟨i,_,he⟩ := rigidity ht hj (fun i => hf' i s hS) (G := fun _ => H s)
      (fun _ => hg' s hS) (fun w hw => by
        obtain ⟨i,he⟩ := h s hS w hw
        exact ⟨i,0,he⟩)
    exact mem_iUnion.mpr ⟨i,hS,he⟩
  obtain ⟨x,hx,hx'⟩ := (hc.dense_compl ℂ).exists_mem_open isOpen_interior hi
  exact hx (interior_subset hx')

end LeanLibrary.InletOrbitClock
