module

public import LeanLibrary.ComplexDynamics.LinkedBand.Data

/-! LinkedBand — Calibrate. -/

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

theorem calibrate {A : ℝ} (e : Precise ε d l μ C δ L O T)
    (b : Selection A (ConicalTravel.threshold d) R ε) (hw : R ≤ μ)
    (hdc : UniformChildSlope.Bound T C δ A (1/256))
    (hb : CriticalInverse.Based h V) (ha : a ∈ ball (0:ℂ) δ)
    (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hv : v ∈ ball (0:ℂ) δ) (hf : sector v) (hi : Sign i) (hvt : TiltedAngle v)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ)) (hk : k ≠ 0) :
    let ψ := O h V a s
    let Y := surface T (restriction ψ) (ψ '' domainV) v i
    ∃ G Z F, Linked h V a s k.natAbs (a⁻¹.re-C+1) (|v⁻¹.re|-C+1) R
      (ConicalTravel.threshold d) G (T h V a s) Y Z F := by
  obtain ⟨G,p⟩ := CriticalInverse.principal_exists hb
  obtain ⟨hφ,E,hq,hg,hm,N,t,r,ht,hfr,hsa⟩ := e.parent hb ha hn hr hs
  obtain ⟨_,_,c⟩ := e.base hb ha hn hr hs
  have room := ConicalChart.calibrated e hb ha hn hr hs (by linarith [b.size])
  have ha' := SectorAtlas.positive hn hr
  have hloc := fun {Z : ℂ → ℂ}
    (hZ : Lift s (band (|v⁻¹.re|-C+1)) (surface T (restriction (O h V a s))
      (O h V a s '' domainV) v i) Z) =>
    on_band b e hφ.based hv hf hi (by linarith) hdc hvt hZ
  dsimp only [surface] at hloc ⊢
  split_ifs at hloc ⊢ with hp
  · have hh : 0 ≤ v⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [abs_of_nonneg hh] at hloc ⊢
    obtain ⟨hc,_,hc'⟩ := e.base hφ.based hv hf.1 (by simpa [abs_of_pos hp] using hf.2) hi
    obtain ⟨Z,hZ,_,_,_,hz⟩ := signed_clock hq hg hfr hm ht hsa hc hd hu hc'.toNormalized
    refine ⟨G,Z,?_⟩
    exact assemble room c p ha' hq hg (Int.natAbs_pos.mpr hk) hZ hc'.analytic hc'.univalent hz
      (hloc hZ)
  have hh : v⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [abs_of_nonpos hh,← mirror_reciprocal] at hloc ⊢
  have hv₁ : angleMirror v ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hv
  have hv₂ : angleMirror v ≠ 0 := by simp [angleMirror,hf.1]
  have hv₃ : |(angleMirror v).im| ≤ (angleMirror v).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  obtain ⟨hc,_,c'⟩ := e.base (mirror_based hφ.based) hv₁ hv₂ hv₃ hi
  obtain ⟨Z,hZ,hz⟩ := flipped_clock hq hg hfr hm ht hsa (flip_input hc) hd hu c'.toNormalized
  refine ⟨G,Z,?_⟩
  exact assemble room c p ha' hq hg (Int.natAbs_pos.mpr hk) hZ (mirror_analytic c'.analytic)
    (mirror_inj c'.univalent) hz (hloc hZ)

end LeanLibrary.LinkedBand
