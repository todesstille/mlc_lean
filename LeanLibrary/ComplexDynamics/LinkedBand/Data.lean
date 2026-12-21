module

public import LeanLibrary.ComplexDynamics.PhysicalLimit.Result

/-! Retain the logarithm and the actual physical branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LinkedBand
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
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

/-- The factorization and the orbit assertions use the same function F. -/
structure Linked (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (m : ℕ) (B P R H : ℝ)
    (G U Y Z F : ℂ → ℂ) : Prop where
  realized : PhysicalBand.Realized h V a s m B P R U Y F
  room : ConicalChart.Room h a U B H
  clear : MarkedCut.Clear h a B U
  principal : CriticalInverse.Principal h V G
  lift : Lift s (band P) Y Z
  located : Located s P R H Z
  factors : EqOn F (CriticalUnion.joint h a G U H ∘ Z) (band P)

theorem assemble (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (ha : 0 < a.re)
    (q : Full h (PetalExtension.source V a) a s U B l E)
    (g : Rotated s b (projection s E) φ) (hm : 0 < m)
    (L : Lift s (band P) Y Z) (hy : AnalyticOnNhd ℂ Y (band P)) (hu : InjOn Y (band P))
    (he : ∀ w ∈ band (P-1), transition s b φ (Z w) (Z (w+1)) ∧
      elapsed s b l E φ (Z w) (Z (w+1)) = m)
    (r : Located s P R H Z) :
    ∃ F, Linked h V a s m B P R H G U Y Z F := by
  have hR : 2 ≤ R := by linarith [r.large]
  have hw := (box_witness L.sign hR r.large).1
  have hx : witness s ∈ band (P-1) := box_band (by linarith [r.width]) hw
  obtain ⟨F,hF,hA,hE,hT⟩ := BandContinuation.continuation d c p q g hm L hy
    (by linarith [r.width]) he r.in_cover hx (r.central _ (before hw))
    (r.central _ (after hw)) r.anchor
  have hc (z : ℂ) (hz : z ∈ box R R) : F z = criticalLift a G U (Z z) := by
    rw [hE (box_band r.width hz),comp_apply,mid_value (r.central z hz)]
  refine ⟨F,?_,d,c,p,L,r,hE⟩
  refine ⟨r.large,r.width,hF,hA,?_,hT,?_,?_⟩
  · intro z hz w hw he
    rw [hc _ hz,hc _ hw] at he
    exact lift_inj L hu (box_band r.width hz) (box_band r.width hw)
      (point_inj c p (r.central _ hz) (r.central _ hw) he)
  · intro z hz
    obtain ⟨k,hk,_,_,hp⟩ := section_cut d c p (r.in_cover hz)
    refine ⟨_,hk,?_,k-1,?_⟩
    · rw [project,ite_eq_left ha]
      exact (translated q.sign _ _).trans (L.projects z hz)
    rw [hE hz]
    exact hp
  intro z hz
  have hn := r.central _ hz
  refine ⟨_,(next_cut c hn).1,?_,?_⟩
  · have hh := translated q.sign (Z z) 2
    rw [Int.cast_ofNat] at hh
    rw [project,ite_eq_left ha]
    exact hh.trans (L.projects z (box_band r.width hz))
  rw [hc z hz]
  exact first c p hn

end LeanLibrary.LinkedBand
