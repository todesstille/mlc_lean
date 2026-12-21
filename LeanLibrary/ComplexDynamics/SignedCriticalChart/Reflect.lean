module

public import LeanLibrary.ComplexDynamics.ReflectedChild.Result

/-! Child and parent of either orientation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedCriticalChart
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

theorem mirror_path (h₀ : Travel h V n x y) :
    Travel (mirror h) (reflectSet V) n (conj x) (conj y) := by
  constructor
  · rw [mirror_iterate,mirror,starRingEnd_self_apply,h₀.endpoint]
  intro j hj
  rw [mirror_iterate,mirror,starRingEnd_self_apply]
  obtain ⟨hu,hn⟩ := h₀.path j hj
  exact ⟨by simpa only [reflectSet,mem_ofPred_eq,starRingEnd_self_apply] using hu,
    by simpa using hn⟩

theorem reflect_box (d : CriticalChartBox.Realized h V a n R H Y) :
    CriticalChartBox.Realized (mirror h) (reflectSet V) (angleMirror a) n R H (mirror Y) := by
  refine ⟨flipped_mark d.1,?_,?_,?_⟩
  · intro z hz
    have hu := (d.2.1 _ (conj_box hz)).star_star
    change AnalyticAt ℂ (mirror Y) (conj (conj z)) at hu
    rwa [starRingEnd_self_apply] at hu
  · intro x hx y hy he
    exact (starRingEnd ℂ).injective (d.2.2.1 (conj_box hx) (conj_box hy)
      ((starRingEnd ℂ).injective he))
  intro z hz
  have ht := mirror_path (d.2.2.2 (conj z) (conj_box hz))
  rw [reflected_map,mirror_source] at ht
  simpa only [mirror,map_add,map_one] using ht

theorem flip_surface (hv : sector v) :
    surface T (mirror h) (reflectSet V) (angleMirror v) i =
      mirror (surface T h V v i) := by
  unfold surface opposite
  rw [mirror_twice,mirror_set_twice,mirror_twice_angle]
  have hn : v.re ≠ 0 := by
    intro he
    have hu := hv.2
    rw [he,abs_zero,abs_nonpos_iff] at hu
    exact hv.1 (Complex.ext he hu)
  rcases lt_or_gt_of_ne hn with h|h
  · simp [angleMirror,not_lt.mpr h.le,h,mirror_twice]
  simp [angleMirror,h,not_lt.mpr h.le]

def childPoint (O T : Operator) (h : ℂ → ℂ) (V : Set ℂ) (a s v i : ℂ) :=
  surface T (SignedFamily.base O h V a s) (coordinate O h V a s '' domainV) v i

theorem reverse_child (ha : ¬ 0 < a.re) (hv : sector v) :
    childPoint O T h V a s v i =
      mirror (surface T (restriction (opposite O h V a s))
        (opposite O h V a s '' domainV) (angleMirror v) i) := by
  rw [childPoint,SignedFamily.base,coordinate,ite_eq_right ha,ite_eq_right ha,← mirror_image]
  have hu := flip_surface (T := T) (h := restriction (opposite O h V a s))
    (V := opposite O h V a s '' domainV) (i := i)
    (v := angleMirror v) (by simpa [LiftSeam.sector,angleMirror] using hv)
  rwa [mirror_twice_angle] at hu

end LeanLibrary.SignedCriticalChart
