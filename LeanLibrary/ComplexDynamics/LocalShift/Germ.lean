module

public import LeanLibrary.ComplexDynamics.LocalShift.Local

/-! LocalShift — Germ. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocalShift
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

theorem Shift.germ (b : Shift h a k x y) (hi : Input h a) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ ∀ᶠ z in 𝓝 x, Shift h a k z (G z) := by
  obtain ⟨m,n,u,hx,hy,heq⟩ := b
  obtain ⟨G,ha,hg⟩ := reverse hi hy
  have hc := regular hi (show x ∈ stay h a m from hx.stays)
  refine ⟨_,ha.comp_of_eq hc hx.last,?_⟩
  have ht := hc.continuousAt
  rw [ContinuousAt,hx.last] at ht
  filter_upwards [ht.eventually hg,neighborhood hi (show x ∈ stay h a m from hx.stays)]
    with z hz h'
  exact ⟨m,n,_,⟨rfl,h'⟩,hz,heq⟩

theorem Shift.left (b : Shift h a k x y) : x ∈ localDisk := by
  obtain ⟨_,_,_,hc,_⟩ := b
  exact hc.initial

theorem Shift.right (b : Shift h a k x y) : y ∈ localDisk := b.symm.left

theorem trip_travel (hb : CriticalInverse.Based h V) (hi : Input h a)
    (b : Trip h a m x y) (hx : x ≠ 0) :
    Travel (twist h (turn a)) (PetalExtension.source V a) m x y := by
  refine ⟨b.last,?_⟩
  intro i hi'
  refine ⟨hb.contains (maps hi (b.stays i hi')),?_⟩
  change (twist h (turn a))^[i] x ≠ 0
  intro he
  have ht : twist h (turn a) 0 = 0 := by simp [twist,(base_data hi.base).zero]
  have hu : Trip h a i 0 0 := by
    refine ⟨(show Function.IsFixedPt _ _ from ht).iterate i,?_⟩
    intro j _
    rw [show (twist h (turn a))^[j] 0 = 0 from (show Function.IsFixedPt _ _ from ht).iterate j]
    exact mem_ball_self (by norm_num [QuantitativeInverse.radius])
  exact hx ((show Trip h a i x 0 from ⟨he,fun j hj => b.stays j (hj.trans hi')⟩).unique hu hi)

theorem Shift.ne (b : Shift h a k x y) (hb : CriticalInverse.Based h V) (hi : Input h a)
    (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨p,q,u,hy,hz,_⟩ := b
  have he := (trip_travel hb hi hy hx).path p le_rfl
  rw [hy.last] at he
  intro hzero
  subst y
  have ht : twist h (turn a) 0 = 0 := by simp [twist,(base_data hi.base).zero]
  exact he.2 (hz.last.symm.trans ((show Function.IsFixedPt _ _ from ht).iterate q))

end LeanLibrary.LocalShift
