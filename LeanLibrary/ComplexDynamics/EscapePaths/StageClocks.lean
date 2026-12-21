module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhysicalSigns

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


def SignedLifts (s : ℂ) (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (C : ℕ → J → ℂ → ℂ) :=
  (s = 1 → PassageLifts F D G E b C) ∧
  (s = -1 → PassageLifts (mirror F) (flip D) (reverseFamily G)
    (reverseSet E) (reverseClock b) (reverseLog C))

theorem SignedLifts.approach (h : SignedLifts s F D G E b C) (hc : LogMotion E b C)
    (hb : BoundaryLoop D b) : SignedApproach s F D G E b C :=
  ⟨fun hs => PassageLifts.approach (h.1 hs) hc hb,
    fun hs => PassageLifts.approach (h.2 hs) hc.reflected hb.reflected⟩

theorem StageLimit.clock_pos (h : StageLimit f₀ g S) (hs : (f₀ 0).direction = 1) :
    FlightClock (fun n => ((f₀ n).ang d).den)
      (fun n => (f₀ n).flight) (fun n => (f₀ n).offset) := by
  intro a
  exact Eventually.of_forall fun p => by simp only [Stage.flight_eq,h.orientation,hs,one_mul]

theorem StageLimit.clock_neg (h : StageLimit f₀ g S) (hs : (f₀ 0).direction = -1) :
    FlightClock (fun n => ((f₀ n).ang d).den)
      (fun n => glass (f₀ n).flight) (glassShift (fun n => (f₀ n).offset)) := by
  intro a
  exact Eventually.of_forall fun p => by
    simp [glass,Stage.flight_eq,h.orientation,hs,glassShift,angleMirror]
    ring

theorem OrientedLoop.lifts (h : OrientedLoop F D G b W Y L Tₙ B (fun n => (f₀ n).offset)
    (f₀ 0).direction c f C b₁ C₁)
    (hs : StageLimit f₀ g S) (he : OffsetLimit f₀ c)
    (hp : Sheet X K)
    (hl : PhysicalLifts X K Vₙ E₁ f C (f₀ 0).direction c (fun n => (f₀ n).offset)
      (fun n => (f₀ n).flight) δ) :
    SignedLifts (f₀ 0).direction X K Vₙ E₁ b₁ C₁ := by
  constructor
  · intro hn
    obtain ⟨rfl,rfl⟩ := h.positive hn
    rw [hn] at hl
    exact PhysicalLifts.positive hl hp (hs.large d le_rfl) (hs.clock_pos hn) he
  intro hn
  obtain ⟨rfl,rfl⟩ := h.negative hn
  rw [hn] at hl
  exact PhysicalLifts.negative hl hp (hs.large d le_rfl) (hs.clock_neg hn) he

end LeanLibrary.EscapePaths
