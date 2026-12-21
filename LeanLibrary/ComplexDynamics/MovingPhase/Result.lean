module

public import LeanLibrary.ComplexDynamics.MovingPhase.Parameter

/-! MovingPhase — Result. -/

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

/-- Moving targets along a compact external set. The unperturbed graph
only has to be regular near its lift. Neither a global Jordan domain
nor global injectivity of the reference function is needed. -/
theorem moving_targets (ho : IsOpen V) (hf : AnalyticOnNhd ℂ f V)
    (hx : IsCompact X) (ha : ContinuousOn A X) (hm : MapsTo A X V)
    (hn : ∀ w ∈ X, deriv f (A w) ≠ 0) (hε : 0 < r) :
    ∃ t > 0, t < r ∧ ∃ η > 0,
    (∀ w ∈ X, closedBall (A w) (2*t) ⊆ V) ∧
    ∀ (P : ℂ → ℂ) (F : ℂ → ℂ → ℂ), AnalyticOnNhd ℂ P V →
      (∀ w ∈ X, AnalyticOnNhd ℂ (F w) (closedBall (A w) (2*t))) →
      ContinuousOn (uncurry F) (tube A X t) →
      (∀ w ∈ X, ∀ z ∈ closedBall (A w) (2*t),
        ‖P z-f z‖ ≤ η ∧ ‖F w z-f (A w)‖ ≤ η) →
      ∃ g, Solves (fun w z => P z-F w z) A X t g ∧ ContinuousOn g X ∧
        (AnalyticOnNhd ℂ A (interior X) → AnalyticOnNhd ℂ (uncurry F) (tube A X t) →
          AnalyticOnNhd ℂ g (interior X)) ∧
        ((∀ z, InjOn (fun w => F w z) {w ∈ X | z ∈ closedBall (A w) (2*t)}) → InjOn g X) := by
  obtain ⟨t,δ,hl,h⟩ := windows ho hf (hx.image_of_continuousOn ha)
    (mapsTo_iff_image_subset.mp hm) (by rintro _ ⟨w,hw,rfl⟩;exact hn w hw) hε
  have hw (w) (h' : w ∈ X) := h.fits _ (mem_image_of_mem A h')
  have hp := h.pos
  have hd := h.lower
  refine ⟨t,hp,hl,δ*t/8,by positivity,hw,?_⟩
  intro P F hP hF hT he
  have hv : MapsTo Prod.snd (tube A X t) V := fun p hp' =>
    hw _ hp'.1 (closedBall_subset_closedBall (by linarith) hp'.2)
  have hc : ContinuousOn (uncurry (fun w z => P z-F w z)) (tube A X t) :=
    (hP.continuousOn.comp continuousOn_snd hv).sub hT
  have hh (w) (hw' : w ∈ X) : AnalyticOnNhd ℂ (fun z => P z - F w z) (closedBall (A w) (2*t)) :=
    fun z hz => (hP z (hw w hw' hz)).fun_sub (hF w hw' z hz)
  have hb (w) (hw' : w ∈ X) (z) (hz : z ∈ closedBall (A w) (2*t)) :
      ‖P z - F w z - (f z - f (A w))‖ ≤ δ*t/4 := by
    obtain ⟨h₁,h₂⟩ := he w hw' z hz
    rw [show P z - F w z - (f z - f (A w)) = P z - f z - (F w z-f (A w)) by abel]
    linarith [norm_sub_le (P z-f z) (F w z-f (A w))]
  obtain ⟨g,hs,hg,hg'⟩ := h.parameter (fun w hw' => mem_image_of_mem A hw') ha hh hc hb
  exact ⟨g,hs,hg,fun hA hF' => hg' hA
    (fun p h' => ((hP _ (hv h')).comp (f := Prod.snd) analyticAt_snd).fun_sub (hF' p h')),
    hs.targets⟩

end LeanLibrary.MovingPhase
