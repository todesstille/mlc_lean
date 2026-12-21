module

public import LeanLibrary.ComplexDynamics.ReflectedChild.Chart
public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Result

/-! ReflectedChild — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReflectedChild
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

theorem child (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h S₀)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hv : v ∈ ball (0:ℂ) δ) (hv' : sector v) (hi : Sign i)
    (hd : -angle h a s = v-k) (hu : s * k = (k.natAbs:ℂ)) (hk : k ≠ 0)
    (hR : 2 ≤ R) (hH : 3 ≤ H) (hw : R ≤ μ+1) (he : ε ≤ allowance)
    (he' : ε*(27+18*(R-1+H)) ≤ 3) (p : CriticalInverse.Principal h S₀ G) :
    let ψ := O h S₀ a s
    let F := ExteriorCylinder.surface T (restriction ψ) (ψ '' domainV) v i
    CriticalChartBox.Realized h S₀ a k.natAbs R H (CriticalChartStep.chart a s G (T h S₀ a s) F) := by
  dsimp only [ExteriorCylinder.surface]
  split_ifs with hpos
  · exact e.rectangle hb ha hn hr hs hv hv'.1 (by simpa [abs_of_pos hpos] using hv'.2)
      hi hd hu hk hR hH hw he he' p
  obtain ⟨hφ,E,hq,hg,hm,N,t,r,ht,hf,hsa⟩ := e.parent hb ha hn hr hs
  have hv₁ : angleMirror v ∈ ball (0:ℂ) δ := by simpa [angleMirror] using hv
  have hv₂ : angleMirror v ≠ 0 := by simp [angleMirror,hv'.1]
  have hv₃ : |(angleMirror v).im| ≤ (angleMirror v).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hpos)] using hv'.2
  obtain ⟨hc,hm',c'⟩ := e.base (mirror_based hφ.based) hv₁ hv₂ hv₃ hi
  have hc' := (e.base hb ha hn hr hs).2.2
  have hd' := e.approx (mirror_based hφ.based) hv₁ hv₂ hv₃ hi hR hH hw he he'
  have u := c'.toNormalized
  obtain ⟨Z,hZ,hz⟩ := flipped_clock hq hg hf hm ht hsa (flip_input hc) hd hu u
  obtain ⟨hsl,hpos⟩ := hd'.tests (flip_sign hs)
  obtain ⟨hmk,ha',hi',_,hp⟩ := ReflectedChild.continuation hc' p hq hg (Int.natAbs_pos.mpr hk)
    (mirror_analytic u.analytic) (flipped_mark u.mark) (mirror_inj u.univalent) hZ hz
    (CriticalChartBox.convex_box R H).isPreconnected (CriticalChartBox.box_band (by linarith))
    (CriticalChartBox.mark_in hR hH) (fun _ hx => flipped_clean (hsl _ (conj_box hx)))
    (CriticalChartBox.convex_box (R-1) H).isPreconnected (fun _ hx => CriticalChartBox.before hx)
    (fun _ hx => CriticalChartBox.after hx) (CriticalChartBox.box_witness hs hR hH).1
    (flipped_anchor hs hpos)
  exact ⟨hmk,ha',hi',hp⟩

end LeanLibrary.ReflectedChild
