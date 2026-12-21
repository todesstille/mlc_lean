module

public import LeanLibrary.ComplexDynamics.HornEntrance.Gate

/-! HornEntrance — Inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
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

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

theorem lift_regular (hs : Sign s) (x : ℂ) : deriv (liftPoint s) x ≠ 0 := by
  have he := (((hasDerivAt_id' x).const_mul (ChildLift.factor s)).cexp.const_mul
    criticalValue).deriv
  change deriv (fun z => criticalValue * Complex.exp (ChildLift.factor s * z)) x ≠ 0
  rw [he]
  exact mul_ne_zero (by norm_num [criticalValue])
    (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (ChildLift.nonzero hs) one_ne_zero))

def passage (s : ℂ) (F : ℕ → ℂ → ℂ) (u : ℂ → ℂ) (i : ℕ) :=
  liftPoint s ∘ pick F u (fun _ => id) i

theorem inverse_at_zero (hs : Sign s) (hf : Moves F₀ f x)
    (hd : deriv f x ≠ 0) (he : f x = 0)
    {P₀ : ℕ → ℂ → Prop} (hp : ∀ᶠ p in AnalyticMotion.along x, P₀ p.1 p.2) :
    ∃ u : ℂ → ℂ, u 0 = x ∧ LeanLibrary.MultiplierRegularity.Coordinate f x u ∧
    Moves (passage s F₀ u) (liftPoint s ∘ u) 0 ∧
    ∃ r > 0, ∀ᶠ i in atTop, Disk (passage s F₀ u i) 0 r ∧
      ∀ z ∈ ball (0:ℂ) r, let y := pick F₀ u (fun _ => id) i z
                         F₀ i y = z ∧ P₀ i y := by
  obtain ⟨u,hu⟩ := LeanLibrary.MultiplierRegularity.coordinate_of_regular hf.analytic hd
  have hx := hu.left.self_of_nhds
  have hr := hu.right
  have ha := hu.inverse
  have hi := hu.inverse_univalent
  rw [he] at hx hr ha hi
  obtain ⟨hm,hq⟩ := SelectedInverse.solve (u := u) (z := 0)
    (show Moves F₀ f (u 0) by rwa [hx]) (by rwa [hx]) ha.continuousAt
    (AnalyticMotion.stationary analyticAt_id) hr
  have he' : Moves (passage s F₀ u) (liftPoint s ∘ u) 0 :=
    (AnalyticMotion.stationary (show AnalyticAt ℂ (liftPoint s) (u 0) from
      analyticAt_const.mul analytic_cylinder)).comp (f := u) (x := 0) hm
  obtain ⟨D,hD,hD'⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (show AnalyticAt ℂ (liftPoint s) (u 0) from analyticAt_const.mul analytic_cylinder)).mpr
      (lift_regular hs _)
  obtain ⟨A,hA,hA'⟩ := hi
  have hd' := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero he'.analytic).mp
    ⟨A ∩ u ⁻¹' D,inter_mem hA (ha.continuousAt hD),
      hD'.comp (hA'.mono inter_subset_left) (fun _ h => h.2)⟩
  obtain ⟨r,hr',hdisk⟩ := SelectedInverse.disk he' hd'
  rw [← hx] at hp
  obtain ⟨V,hV,hv,hf'⟩ := AnalyticMotion.unpack (x := 0)
    (P := fun i z => F₀ i (pick F₀ u (fun _ => id) i z) = z ∧ P₀ i (pick F₀ u (fun _ => id) i z))
    (hq.and (hm.limit.pair.eventually hp) |>.mono fun p h => ⟨h.1.1,h.2⟩)
  obtain ⟨δ,hδ,hi'⟩ := Metric.isOpen_iff.mp hV _ hv
  have hsub : ball (0:ℂ) (min r δ) ⊆ ball 0 r := ball_subset_ball (min_le_left ..)
  have ht := lt_min hr' hδ
  refine ⟨u,hx,hu,he',_,ht,?_⟩
  filter_upwards [hdisk,hf'] with i hb hb'
  refine ⟨⟨ht,hb.analytic.mono hsub,hb.injective.mono hsub⟩,?_⟩
  intro z hz
  have hz' := hb' z (hi' (ball_subset_ball (min_le_right r δ) hz))
  exact hz'

end LeanLibrary.HornEntrance
