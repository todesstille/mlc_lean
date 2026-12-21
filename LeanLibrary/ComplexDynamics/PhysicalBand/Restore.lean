module

public import LeanLibrary.ComplexDynamics.PhysicalBand.Positive

/-! PhysicalBand — Restore. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalBand
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

variable {j' k' : ℤ} {p q r' : ℕ}

theorem restore_time (p : Travel (twist (mirror h) (turn (angleMirror a)))
    (PetalExtension.source (reflectSet V) (angleMirror a)) m x y) :
    Travel (twist h (turn a)) (PetalExtension.source V a) m (conj x) (conj y) := by
  have ht := mirror_path p
  rwa [reflected_map,mirror_source,mirror_twice,mirror_twice_angle,mirror_set_twice] at ht

theorem restore_motion (p : Motion (twist (mirror h) (turn (angleMirror a)))
    (PetalExtension.source (reflectSet V) (angleMirror a)) k x y) :
    Motion (twist h (turn a)) (PetalExtension.source V a) k (conj x) (conj y) := by
  rcases p with ⟨_,he,ht⟩|⟨_,he,ht⟩
  · exact .inl ⟨_,he,restore_time ht⟩
  exact .inr ⟨_,he,restore_time ht⟩

theorem restore (ha : ¬ 0 < a.re)
    (lk : Realized (mirror h) (reflectSet V) (angleMirror a) s m B P R U Y Z)
    (hr : 0 < (angleMirror a).re) :
    Realized h V a s m B P R (mirror U) (mirror Y) (mirror Z) := by
  refine ⟨lk.size,lk.width,flipped_mark lk.mark,mirror_analytic lk.holomorphic,?_,?_,?_,?_⟩
  · intro x hx y hy he
    exact (starRingEnd ℂ).injective (lk.injective (conj_box hx) (conj_box hy)
      ((starRingEnd ℂ).injective he))
  · intro z hz
    simpa only [mirror,map_add,map_one] using restore_time (lk.step _ (conj_band hz))
  · intro z hz
    obtain ⟨w,hw,he,k,hf⟩ := lk.reads (conj z) (conj_band hz)
    rw [project,ite_eq_left hr] at he
    refine ⟨conj w,conj_band hw,?_,k,?_⟩
    · rw [project,ite_eq_right ha,starRingEnd_self_apply,he,mirror]
    simpa only [mirror,starRingEnd_self_apply] using restore_motion hf
  intro z hz
  obtain ⟨w,hw,he,hf⟩ := lk.central (conj z) (conj_box hz)
  rw [project,ite_eq_left hr] at he
  refine ⟨conj w,conj_band hw,?_,?_⟩
  · rw [project,ite_eq_right ha,starRingEnd_self_apply,he,mirror]
  simpa only [mirror,starRingEnd_self_apply] using restore_time hf

end LeanLibrary.PhysicalBand
