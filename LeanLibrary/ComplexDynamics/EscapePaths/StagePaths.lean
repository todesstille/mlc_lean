module

public import LeanLibrary.ComplexDynamics.EscapePaths.BothClocks

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}

variable {f₃ : ℕ → Stage e.selection (d+1)} {σ : J → J} {A₀ : ℂ}

open LeanLibrary.ProperInverseDisk
local notation "Q₀" => normalizeValue Qzero
local notation "D₀" => ({(4:ℂ)}ᶜ : Set ℂ)

open LeanLibrary.SignedFatouSheet
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}
variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

variable {E₁ : ℕ → ℂ → Set ℂ} {B₁ : ℕ → ℂ → ℂ} {Tₙ : ℕ → ℂ × ℂ → ℂ}
variable {Z : ℂ → ℂ} {η₀ : ℂ} {m₁ : ℤ}

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}

open LeanLibrary.ConicalChart
variable {ρ κ₀ : ℝ} {Λ : ℂ → ℂ}

open LeanLibrary.OrbitComparison LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel LeanLibrary.ChildLift
open LeanLibrary.ReflectedChild
variable {X₀ : ℂ → ℂ}

open LeanLibrary.PhysicalFlight LeanLibrary.FixedPointSplitting
variable {F₀ U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {R₁ : ℂ → ℝ}
variable {P₂ P₃ : ℂ × ℂ → ℂ}

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}


/-- All input for both crossing the current stage and constructing
the next stage. The paths in both conclusions are the same. -/
structure StagePaths (f : ℕ → Stage o d) (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) (b : J → ℂ) (C : ℕ → J → ℂ → ℂ) : Prop
    extends StageMap f F D G where
  positive : (f 0).direction = 1 → EndCharts F D
  negative : (f 0).direction = -1 → EndCharts (mirror F) (flip D)
  boundary : BoundaryLoop D b
  motion : LogMotion (fun n => (f n).escapingSet) b C
  high : HighLifts F D G (fun n => (f n).escapingSet) (f 0).direction (coneWidth d)
  lifts : SignedLifts (f 0).direction F D G (fun n => (f n).escapingSet) b C

def HasPaths (f : ℕ → Stage o d) := ∃ F D G b C, StagePaths f F D G b C

theorem StagePaths.link (h : StagePaths f₂ F D G b C) (hp : StageLimit f₂ g S) :
    ∃ q σ, Injective q ∧ LinkData F D G (fun n => (f₂ n).escapingSet)
      b (projectMotion C) q σ := by
  obtain ⟨q,hq,hi⟩ := hp.arc h.sheet h.disks h.family h.matching
  have hh := h.lifts.approach h.motion h.boundary
  have h₁ := (hp.disk h.sheet h.disks h.family h.matching).1
    (show (1:ℂ) ∈ ball (0:ℂ) (27/8) from mem_ball_zero_iff.mpr (by norm_num))
  exact ⟨q,_,hi,h.sheet,hq,h.family.at_root turn_jet.2.1,h.reads,h.boundary,h.motion.motion,
    h.motion.meets,hh.attach (f₂ 0).sign_direction h.sheet h.connected h₁
      h.positive h.negative h.boundary h.family h.reads h.motion⟩

theorem OriginLimit.links (h : OriginLimit f₅ F S) (hs : Slanted e ρ L) :
    let G := originExtended f₅ baseAction
    let E := fun n => (f₅ n).escapingSet
    ∃ g D b q σ, OriginMap f₅ g D G ∧ Injective q ∧
      LinkData g D G E b (projectMotion (still b)) q σ ∧
      HighLifts g D G E (f₅ 0).direction (coneWidth 0) := by
  obtain ⟨Y,U,b,_,hu,ho,hp,hm,hpos,hneg,hb,hl,he⟩ := h.first
  obtain ⟨q,hq,hi⟩ := h.arc hm.sheet hm.disks hm.family hm.matching
  have ha : SignedApproach (f₅ 0).direction _ _ (originExtended f₅ baseAction)
      (fun n => (f₅ n).escapingSet) b (still b) :=
    ⟨fun h' => PassageLifts.approach (h.first_positive hu ho hp hb.cont he h') hl hb,
      fun h' => PassageLifts.approach (h.first_negative hu ho hp hb.cont he h') hl.reflected hb.reflected⟩
  have h₁ := (h.disk hm.sheet hm.disks hm.family hm.matching).1
    (show (1:ℂ) ∈ ball (0:ℂ) (27/8) from mem_ball_zero_iff.mpr (by norm_num))
  exact ⟨_,_,_,q,_,hm,hi,⟨hm.sheet,hq,hm.family.at_root turn_jet.2.1,hm.reads,hb,hl.motion,
    hl.meets,ha.attach hp.sign hm.sheet hm.connected h₁ hpos hneg hb hm.family hm.reads hl⟩,
    h.high_lifts hs hu ho hp hm.family⟩

end LeanLibrary.EscapePaths
