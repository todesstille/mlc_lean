module

public import LeanLibrary.ComplexDynamics.OutgoingPassage.Result

/-! Convergence of marked logarithms on convex domains from one moving value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingHornLog
open LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
open LeanLibrary.TransportWinding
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

variable {E₀ : ℂ → ℂ}

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}
variable {A₀ : ℕ → Set ℂ} {c : ℂ}

structure Data (F X : ℕ → ℂ → ℂ) (U : ℂ → ℂ) (s : ℂ) (A : Set ℂ) : Prop where
  sign : Sign s
  convex : Convex ℝ A
  regular : AnalyticOnNhd ℂ U A
  nonzero : ∀ z ∈ A, U z ≠ 0
  motion : ∀ z ∈ A, Moves F U z
  compact : ∀ K : Set ℂ, IsCompact K → K ⊆ A → ∀ᶠ n in atTop,
    ContinuousOn (X n) K ∧ AnalyticOnNhd ℂ (X n) (interior K) ∧
    ∀ z ∈ K, Complex.exp (ChildLift.factor s * X n z) = F n z / criticalValue

def short (f g : ℂ → ℂ) (z : ℂ) := Complex.log (f z / g z)

theorem Data.small (d : Data F X U s A) (hx : x ∈ A) :
    Joint (fun n => short (F n) U) x 0 ∧
    ∀ᶠ p in AnalyticMotion.along x, F p.1 p.2 / U p.2 ∈ Complex.slitPlane := by
  have hh := (d.motion _ hx).limit.div (((d.regular x hx).continuousAt.tendsto).comp
    (point_limit (x := x))) (d.nonzero _ hx)
  rw [div_self (d.nonzero _ hx)] at hh
  have he := hh.clog one_mem_slitPlane
  rw [Complex.log_one] at he
  exact ⟨he,hh.eventually (isOpen_slitPlane.eventually_mem one_mem_slitPlane)⟩

theorem Data.compare (d : Data F X U s A) {K : Set ℂ} (hk : IsCompact K)
    (hi : K ⊆ A) (hc : IsPreconnected K) (hW : ContinuousOn W A)
    (he : ∀ z ∈ A, Complex.exp (W z) = U z) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ∀ y ∈ K,
      ChildLift.factor s * (X n z - X n y) =
        W z - W y + short (F n) U z - short (F n) U y := by
  have hs := AnalyticMotion.compact hk (P := fun n x => F n x / U x ∈ Complex.slitPlane)
    (fun z hz => (d.small (hi hz)).2)
  have hu := AnalyticMotion.compact hk (P := fun n x => ContinuousAt (F n) x)
    (by
      intro z hz
      exact ((d.motion z (hi hz)).regular.mono fun _ hr => hr.continuousAt))
  filter_upwards [d.compact K hk hi,hs,hu] with n hn hm ht
  let G := fun z => ChildLift.factor s * X n z - W z - short (F n) U z
  have hg : ContinuousOn G K := by
    refine ((continuousOn_const.mul hn.1).sub (hW.mono hi)).sub ?_
    intro z hz
    exact (((ht z hz).div (d.regular _ (hi hz)).continuousAt (d.nonzero _ (hi hz))).clog
      (hm z hz)).continuousWithinAt
  have hv (z : ℂ) (hz : z ∈ K) : Complex.exp (G z) = (criticalValue)⁻¹ := by
    unfold G short
    rw [Complex.exp_sub,Complex.exp_sub,hn.2.2 _ hz,he _ (hi hz),
      Complex.exp_log (slitPlane_ne_zero (hm z hz))]
    have h₀ := d.nonzero _ (hi hz)
    have h₁ := (div_ne_zero_iff.mp (slitPlane_ne_zero (hm z hz))).1
    have h₂ : criticalValue ≠ 0 := by norm_num [criticalValue]
    field_simp
  intro z hz y hy
  have hh : G z = G y := Complex.isCoveringMap_exp.constOn_of_comp hc hg
    (fun u hu v hv' => Subtype.ext ((hv u hu).trans (hv v hv').symm)) hz hy
  unfold G at hh
  linear_combination hh

end LeanLibrary.MovingHornLog
