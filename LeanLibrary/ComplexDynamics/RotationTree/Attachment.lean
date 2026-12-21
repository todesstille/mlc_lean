module

public import LeanLibrary.ComplexDynamics.BlockFraction.Result
public import LeanLibrary.ComplexDynamics.RationalSatelliteChains.Result
public import LeanLibrary.ComplexDynamics.FixedPairUniqueness.Result

/-! Coordinates of an actual satellite attachment on its two closed components. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationTree

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem primary (e : Extends 1 a H) (hw : w ∈ closedDisk) :
    H w = cardioidParam w := by
  rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with h|h
  · have hd : w ∈ disk := mem_ball_zero_iff.mpr h
    obtain ⟨z,hz⟩ := e.inside.locus_subset (e.inside.backward hd)
    have hv := (mu_eq hz).symm.trans (e.inside.right hd)
    rw [value,iterate_one] at hv
    exact (FixedPairUniqueness.fixed_multiplier_cardioid
      (minimalPeriod_eq_one_iff_isFixedPt.mp hz.period)).trans (congrArg cardioidParam hv)
  obtain ⟨z,hz,_,_⟩ := e.boundary w h
  have hv := hz.mult
  rw [value,iterate_one] at hv
  exact (FixedPairUniqueness.fixed_multiplier_cardioid hz.fixed).trans (congrArg cardioidParam hv)

theorem aligned (hp : 0 < p) (e : Extends p a H) (hq : 1 < θ.den)
    (hs : RationalAttachments.Step p θ.den (region p a) θ (V,c)) :
    ∃ a₀ J, V = region (p*θ.den) a₀ ∧ Extends (p*θ.den) a₀ J ∧
      J 1 = c ∧ J 1 = H (turn (θ:ℂ)) := by
  obtain ⟨b,hb,hb'⟩ := (component_iff (locus_eq _)).mp hs.1
  change V = _ at hb'
  subst V
  have hlt : p < p*θ.den := by exact lt_mul_of_one_lt_right hp hq
  obtain ⟨J,g⟩ := extension (hp.trans hlt) hb
  have he := (ComponentIntersections.ordered_contact hp hlt e g hs.2.1).1
  have hl := (SatelliteAttachment.unit_root hq (angle_order θ)).1
  exact ⟨b,J,rfl,g,he,he.trans (step_parameter hp e hl hs.2).symm⟩

/-- An inverse multiplier chart in the first log-rotation plane. -/
structure Node (p : ℕ) (V : Set ℂ) (r : ℝ) (P : ℂ → ℂ) : Prop where
  period : 0 < p
  analytic : AnalyticOnNhd ℂ P (ball 0 r)
  injective : InjOn P (ball 0 r)
  physical : ∃ a H, V = region p a ∧ Extends p a H ∧
    EqOn (param ∘ P) (H ∘ turn) (upper r)

theorem start (r : ℝ) : Node 1 mainCardioid r id := by
  obtain ⟨a,ha,he⟩ := (component_iff (locus_eq _)).mp (cardioid_component fixed_locus)
  obtain ⟨H,e⟩ := extension Nat.one_pos ha
  exact ⟨Nat.one_pos,fun _ _ => analyticAt_id,injOn_id _,a,H,he,e,
    fun _ hu => (primary e (closed_upper hu.2)).symm⟩

end LeanLibrary.RotationTree
