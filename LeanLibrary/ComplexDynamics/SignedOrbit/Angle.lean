module

public import LeanLibrary.ComplexDynamics.SignedOrbit.Reflection

/-! Conjugating domains and the second logarithmic multiplier. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedOrbit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CylinderOrbit LeanLibrary.ReflectedLift LeanLibrary.SectorReflection
open scoped ComplexConjugate
open LeanLibrary.CylinderGerm
open LeanLibrary.SectorAtlas LeanLibrary.FatouStrip LeanLibrary.PetalProjection
open LeanLibrary.TransitionGerm LeanLibrary.PeriodicLift
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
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

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable {F π₀ : ℂ → ℂ} {τ : ℕ → ℕ} {i : ℕ} {A : ℝ} {φ : ℂ → ℂ}

theorem mirror_window (ha : turn a ∈ FixedPointSplitting.window) :
    turn (angleMirror a) ∈ FixedPointSplitting.window := by
  rw [← mirror_rotation]
  rw [FixedPointSplitting.window,mem_ball,dist_eq_norm,← map_one (conj : ℂ →+* ℂ),
    ← map_sub,norm_conj,← dist_eq_norm]
  exact ha

theorem mirror_fixed_point (hh : h ∈ baseClass) (ha : turn a ∈ FixedPointSplitting.window) :
    fixedPt (mirror h) (angleMirror a) = conj (fixedPt h a) := by
  obtain ⟨_,hl,hu⟩ := FixedPointSplitting.size hh ha
  have hh' := mirror_base hh
  have ha' := mirror_window ha
  have hs : fixedPt h a ∈ {z | z ∈ localDisk ∧ twist h (turn a) z = z} := by
    rw [fixed_set hh ha];exact Or.inr rfl
  have ht : conj (fixedPt h a) ∈ {z | z ∈ localDisk ∧
      twist (mirror h) (turn (angleMirror a)) z = z} := by
    refine ⟨?_,?_⟩
    · simpa only [localDisk,mem_ball_zero_iff,norm_conj] using hs.1
    rw [← reflected_map,mirror,starRingEnd_self_apply,hs.2]
  rw [fixed_set hh' ha'] at ht
  rcases ht with he|he
  · have hz : conj (fixedPt h a) = 0 := he
    rw [hz]
    obtain ⟨_,hl',hu'⟩ := FixedPointSplitting.size hh' ha'
    apply (sigma_zero_iff hl' hu').mpr
    rw [← mirror_rotation,(sigma_zero_iff hl hu).mp (by simpa [fixedPt] using hz),map_one]
  exact (show conj (fixedPt h a) = _ from he).symm

theorem mirror_second (hh : h ∈ baseClass) (ha : turn a ∈ FixedPointSplitting.window) :
    second (mirror h) (turn (angleMirror a)) = conj (second h (turn a)) := by
  have hm := (sigma_germ (source_data hh ha) (window_bounds ha).1).2
  have hb : turn a * fixedPt h a ∈ ball (0:ℂ) (1/2) := by
    rw [fixedPt,hm]
    exact ball_subset_ball (by norm_num [QuantitativeInverse.radius]) (source_data hh ha).range
  have hd : AnalyticAt ℂ (twist h (turn a)) (fixedPt h a) :=
    ((base_data hh).analytic _ hb).comp (f := fun z => turn a * z)
      (analyticAt_const.fun_mul analyticAt_id)
  change deriv (twist (mirror h) (turn (angleMirror a))) (fixedPt (mirror h) (angleMirror a)) = _
  rw [← reflected_map,mirror_fixed_point hh ha]
  exact (reflected_derivative hd.differentiableAt.hasDerivAt).deriv

theorem mirror_beta (hh : h ∈ baseClass) (ha : turn a ∈ FixedPointSplitting.window) :
    beta (mirror h) (angleMirror a) = angleMirror (beta h a) := by
  have hh' : (second h (turn a)).arg < Real.pi := by
    exact arg_lt_pi_iff.mpr ((second_slit hh ha).imp_left fun hu => hu.le)
  have hc : conj kappa = -kappa := by simp [kappa,map_ofNat]
  rw [beta,mirror_second hh ha,Complex.log_conj _ hh'.ne,angleMirror,beta,map_div₀,hc,div_neg,neg_neg]

theorem mirror_angle (hh : h ∈ baseClass) (ha : turn a ∈ FixedPointSplitting.window) (s : ℂ) :
    angle (mirror h) (angleMirror a) s = angleMirror (angle h a s) := by
  unfold angle
  rw [mirror_beta hh ha]
  split <;> simp [angleMirror]

end LeanLibrary.SignedOrbit
