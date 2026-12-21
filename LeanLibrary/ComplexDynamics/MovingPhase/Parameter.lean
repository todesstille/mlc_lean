module

public import LeanLibrary.ComplexDynamics.MovingPhase.Equation

/-! MovingPhase — Parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingPhase

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.StripCuts

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


open scoped NNReal
variable {X Y : Set ℂ} {d : ℂ → ℂ}

theorem Window.parameter (h : Window f V Y r δ) (ha : MapsTo A X Y)
    (hc : ContinuousOn A X) (hf : ∀ w ∈ X, AnalyticOnNhd ℂ (F w) (closedBall (A w) (2*r)))
    (ht : ContinuousOn (uncurry F) (tube A X r))
    (he : ∀ w ∈ X, ∀ z ∈ closedBall (A w) (2*r),
      ‖F w z - (f z - f (A w))‖ ≤ δ*r/4) :
    ∃ g, Solves F A X r g ∧ ContinuousOn g X ∧
      (AnalyticOnNhd ℂ A (interior X) → AnalyticOnNhd ℂ (uncurry F) (tube A X r) →
        AnalyticOnNhd ℂ g (interior X)) := by
  obtain ⟨g,hs,hg⟩ := h.solve ha hf he
  have hu (w) (hw : w ∈ X) : A w ∈ V :=
    h.fits _ (ha hw) (mem_closedBall_self (by linarith [h.pos]))
  have hd : ContinuousOn (deriv f ∘ A) X :=
    h.regular.deriv.continuousOn.comp hc (fun _ hw => hu _ hw)
  have he' : ContinuousOn (uncurry (correct f A F)) (tube A X r) := by
    exact continuousOn_snd.sub (ht.div
      (hd.comp continuousOn_fst (fun _ hp => hp.1)) (fun _ hp => h.nonzero (ha hp.1)))
  refine ⟨g,hs,hg.continuous hc he',?_⟩
  intro hA hF
  have hi : Selection (correct f A F) A (interior X) r g :=
    ⟨fun _ hw => hg.local_map _ (interior_subset hw),fun _ hw => hg.distance _ (interior_subset hw),
      fun _ hw => hg.equation _ (interior_subset hw),fun _ hw => hg.unique _ (interior_subset hw)⟩
  rw [← interior_interior (s := X)]
  apply hi.analytic (hc.mono interior_subset)
  intro p hp
  have hx := interior_subset hp.1
  have hd' := (h.regular.deriv _ (hu _ hx)).comp (f := A) (hA _ hp.1)
  exact analyticAt_snd.fun_sub ((hF p ⟨hx,hp.2⟩).fun_div
    (hd'.comp (f := Prod.fst) analyticAt_fst) (h.nonzero (ha hx)))

theorem Solves.targets (h : Solves (fun w z => f z-F w z) A X r g)
    (hi : ∀ z, InjOn (fun w => F w z) {w ∈ X | z ∈ closedBall (A w) (2*r)}) :
    InjOn g X := by
  have he (w) (hw : w ∈ X) : g w ∈ closedBall (A w) (2*r) :=
    mem_closedBall.mpr (by linarith [h.distance w hw,h.pos])
  intro u hu v hv huv
  have hx := he u hu
  have hy := sub_eq_zero.mp (h.equation _ hu)
  rw [huv] at hx hy
  exact hi (g v) ⟨hu,hx⟩ ⟨hv,he v hv⟩ (hy.symm.trans (sub_eq_zero.mp (h.equation _ hv)))

end LeanLibrary.MovingPhase
