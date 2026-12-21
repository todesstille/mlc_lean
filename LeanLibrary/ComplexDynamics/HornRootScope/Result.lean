module

public import LeanLibrary.ComplexDynamics.HornAssembly.Result

/-! Domain test for a finite outgoing orbit hitting zero. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornRootScope
open LeanLibrary.HornExterior
open LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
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

def Preserves (h : ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∀ x ∈ V, x ≠ 0 → h x ≠ 0

theorem Preserves.iterate (p : Preserves h V) (hx : x ≠ 0)
    (ht : follows h V n x) : h^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact p _ (ht n (by omega)) (ih fun j hj => ht _ (by omega))

theorem Preserves.excludes (p : Preserves h V) (q : Repeller h g C) :
    ¬ HornEntrance.Root h g V C t n x := by
  intro b
  exact p.iterate (q.omits _ b.start).1 b.path b.hit

theorem represented (b : Represents h φ) : Preserves h (φ '' domainV) := by
  rintro _ ⟨y,hy,rfl⟩ hn
  have he : h (φ y) = model y := b.equation hy
  rw [he]
  refine ModelCollar.model_ne (ParabolicReturn.domain_sub hy) ?_
  rintro rfl
  exact hn b.normal.map_zero

theorem only_polynomial (p : CriticalInverse.Based h V) (q : Repeller h g C)
    (b : HornEntrance.Root h g V C t n x) : h = Qzero ∧ V = univ := by
  rcases p with hp|⟨φ,hφ,rfl⟩
  · exact hp
  exact False.elim ((represented hφ).excludes q b)

theorem projection (s z : ℂ) : liftPoint s z ≠ 0 :=
  mul_ne_zero (by norm_num [criticalValue]) (Complex.exp_ne_zero _)

theorem ordinary_ne (p : HornExterior.Window h a s U B K x y) : y ≠ 0 := by
  obtain ⟨_,w,_,_,_,_,_,_,_,rfl,_⟩ := p
  exact projection s w

theorem exterior_ne (s x : ℂ) (E₀ g : ℂ → ℂ) (A : Set ℂ) (r : ℝ) :
    HornExterior.horn s E₀ g A r x ≠ 0 := projection _ _

theorem assembled (p : Preserves f V) (E₀ g : ℂ → ℂ) (A : Set ℂ) (r : ℝ) :
    Preserves (HornAssembly.join f (HornExterior.horn s E₀ g A r)
      (HornExterior.zone E₀ g A r))
      (HornAssembly.onSheet f (HornExterior.horn s E₀ g A r)
        (HornExterior.zone E₀ g A r) V) := by
  rintro x (hx|⟨hx,_,he⟩) hn
  · rw [HornAssembly.right hx]
    exact exterior_ne s x E₀ g A r
  rw [he.self_of_nhds]
  exact p x (interior_subset hx) hn

theorem twist_preserves (p : Preserves h V) (a : ℂ) :
    Preserves (twist h (turn a)) (PetalExtension.source V a) :=
  fun _ hx hn => p _ hx (mul_ne_zero (Complex.exp_ne_zero _) hn)

theorem no_start {E₀ : ℂ → ℂ} (b : Represents h φ)
    (d : NormalizedTransit.Normalized h a B U) :
    ¬ HornExterior.Starts s (twist h (turn a)) U
        (PetalExtension.source (φ '' domainV) a) n B r K E₀ := by
  intro st
  obtain ⟨w,hw,_,_,hp,he⟩ := st.access 0 (mem_ball_self st.disk.positive)
  exact (twist_preserves (represented b) a).iterate (d.avoids (interior_subset hw)).1 hp he

theorem quadratic_zero : (-16/27:ℂ) ≠ 0 ∧ Qzero (-16/27) = 0 := by
  norm_num [Qzero]

end LeanLibrary.HornRootScope
