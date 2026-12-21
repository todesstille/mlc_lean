module

public import LeanLibrary.ComplexDynamics.PhaseTargets.Chart

/-! PhaseTargets — Solve. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseTargets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

structure Realizes (P : ℂ → ℂ) (F : ℂ → ℂ → ℂ) (K : Set ℂ) (B : ℝ)
    (N : ℕ) (g : ℂ → ℂ) : Prop where
  continuous : ContinuousOn g K
  small : ∀ u ∈ K, ‖g u‖ ≤ B
  branch : ∀ u ∈ K, P (F u (g u)) = g u
  unique : ∀ u ∈ K, ∀ t ∈ closedBall 0 (4*B), P (F u t) = t → t = g u
  orbit_eq : ∀ u ∈ K, orbit Qzero (angle N (g u)) N = F u (g u)^2
  analytic : AnalyticOnNhd ℂ (uncurry F) (K ×ˢ closedBall 0 (2*B)) →
    AnalyticOnNhd ℂ g (interior K)
  injective : (∀ t ∈ closedBall (0:ℂ) B, InjOn (fun u => F u t) K) → InjOn g K

theorem Chart.realize (h : Chart P S B N) (ha : Admissible F K S B) :
    ∃ g, Realizes P F K B N g := by
  let D := fun u => P ∘ F u
  let A := fun _ : ℂ => (0:ℂ)
  obtain ⟨g,hg⟩ := MovingPhase.select (F := D) (A := A) (X := K) (fun u hu => h.contract ha hu)
  have hc : tube A K (2*B) ⊆ K ×ˢ closedBall 0 (4*B) :=
    fun _ hp => ⟨hp.1,closedBall_subset_closedBall (by linarith [h.pos]) hp.2⟩
  have hm : MapsTo (uncurry F) (tube A K (2*B)) S := fun p hp =>
    ha.maps _ hp.1 (hc hp).2
  have hl (u) (hu : u ∈ K) : ‖g u‖ ≤ B := by
    simpa only [A,dist_zero_right,show 2*B/2=B by ring] using hg.distance u hu
  have hi (u) (hu : u ∈ K) : F u (g u) ∈ S := hm (x := (u,g u)) ⟨hu,hg.mem hu⟩
  have he (u) (hu : u ∈ K) : P (F u (g u)) = g u := hg.equation u hu
  refine ⟨g,hg.continuous continuousOn_const (h.regular.continuousOn.comp
    (ha.continuous.mono hc) hm),hl,he,?_,?_,?_,?_⟩
  · intro u hu t ht he'
    apply hg.unique u hu t _ he'
    rwa [show 2*(2*B) = 4*B by ring]
  · intro u hu
    have hh := h.hits _ (hi _ hu)
    rwa [he u hu] at hh
  · intro hh
    exact hg.analytic continuousOn_const (h.regular.comp hh hm)
  intro h' u hu v hv he'
  have hv' := hi v hv
  have hv'' := he v hv
  rw [← he'] at hv' hv''
  exact h' _ (mem_closedBall_zero_iff.mpr (hl u hu)) hu hv
    (h.injective (hi u hu) hv' ((he u hu).trans hv''.symm))

theorem Realizes.agree {F' : ℂ → ℂ → ℂ} {g' : ℂ → ℂ} {L : Set ℂ}
    (h : Realizes P F K B N g) (h' : Realizes P F' L B N g')
    (hu : u ∈ K) (hv : v ∈ L) (he : F u (g u) = F' v (g u)) :
    g u = g' v := by
  apply h'.unique v hv _ (mem_closedBall_zero_iff.mpr (by linarith [h.small _ hu,norm_nonneg (g u)]))
  rw [← he,h.branch u hu]

end LeanLibrary.PhaseTargets
