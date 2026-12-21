module

public import LeanLibrary.ComplexDynamics.ForwardReading.Access

/-! ForwardReading — Projection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardReading
open LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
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


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

theorem power (h : AnalyticOnNhd ℂ f V) (ht : Travel f V m x y) :
    AnalyticAt ℂ (f^[m]) x := by
  suffices hh : ∀ i ≤ m, AnalyticAt ℂ (f^[i]) x from hh m le_rfl
  intro i
  induction i with
  | zero => exact fun _ => analyticAt_id
  | succ i ih =>
    intro hle
    rw [iterate_succ']
    exact (h _ (ht.path i (by omega)).1).comp (ih (by omega))

theorem regular_rho (c : NormalizedTransit.Normalized h a B U)
    (p : CriticalInverse.Based h V) (hl : 1 < z.re) (hu : z.re < B)
    (ht : Travel (twist h (turn a)) (PetalExtension.source V a) m x (U z)) :
    AnalyticAt ℂ (rho h a U B m) x := by
  have hb : z ∈ band B := ⟨hl.le,hu.le⟩
  have he : id =ᶠ[𝓝 z] invFunOn U (band B) ∘ U := by
    filter_upwards [continuous_re.continuousAt.eventually (Ioo_mem_nhds hl hu)] with y hy
    exact (c.univalent.leftInvOn_invFunOn (show y ∈ band B from ⟨hy.1.le,hy.2.le⟩)).symm
  have hi := (analyticAt_comp_iff_of_deriv_ne_zero (c.analytic _ hb) (c.regular _ hb)).mp
    (analyticAt_id.congr he)
  rw [← ht.endpoint] at hi
  exact (hi.comp (power (SignedOrbit.twist_analytic p a) ht)).sub analyticAt_const

structure Access (h : ℂ → ℂ) (V : Set ℂ) (a s : ℂ) (U : ℂ → ℂ)
    (B : ℝ) (m : ℕ) (x y z : ℂ) : Prop where
  travel : Travel (twist h (turn a)) (PetalExtension.source V a) m x (U (z+1+m))
  interior : 1 < (z+1+m).re ∧ (z+1+m).re < B
  analytic : AnalyticAt ℂ (rho h a U B m) x
  log : rho h a U B m x = z+1
  projects : liftPoint s (rho h a U B m x) = y

theorem access (q : Linked h V a s n B P R H G U Y Z f) (hw : w ∈ band P)
    (hl : 3 ≤ (Z w+1+m).re) (hu : (Z w+1+m).re < B) :
    Access h V a s U B m (f w) (Y w) (Z w) := by
  rw [q.factors hw,Function.comp_apply]
  have ht := forward q.room q.clear q.principal (q.located.in_cover hw) hl hu.le
  have hr := read q.room q.clear q.principal (q.located.in_cover hw) hl hu.le
  have hs : 1 < (Z w+1+m).re := by linarith
  refine ⟨ht,⟨hs,hu⟩,regular_rho q.clear.toNormalized q.principal.based hs hu ht,hr,?_⟩
  rw [hr]
  have hh := PhysicalBand.translated q.lift.sign (Z w) 1
  rw [Int.cast_one] at hh
  exact hh.trans (q.lift.projects _ hw)

end LeanLibrary.ForwardReading
