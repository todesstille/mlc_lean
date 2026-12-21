module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginClock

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

open LeanLibrary.SignedFatouSheet LeanLibrary.AlignedReturn
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}


def Origin.family (_f : Origin o) (_a : ℂ) := Qzero
def Origin.domain (_f : Origin o) (_a : ℂ) := (univ : Set ℂ)
def Origin.external (_f : Origin o) := ExteriorCylinder.start

theorem Origin.Valid.parent_based (_h : u₁.Valid t) :
    Based (u₁.family (u₁.angle t)) (u₁.domain (u₁.angle t)) :=
  Or.inl ⟨rfl,rfl⟩

def Origin.band (f : Origin o) (t : ℂ) :=
  OrbitComparison.band (|(f.angle t)⁻¹.re|-o.loss+1)

def Origin.projection (f : Origin o) (t w : ℂ) :=
  turn t * cylinder (orient (f.angle t) 1) w

theorem Origin.scaled_projection (f : Origin o) (t w : ℂ) :
    scaled t (f.projection t w) = ExteriorCylinder.project (f.angle t) 1 w := by
  rw [SignedFatouSheet.formula _ _ (show SheetVertex.Sign 1 from Or.inl rfl)]
  have he : turn t ≠ 0 := Complex.exp_ne_zero _
  rw [scaled,projection,mul_div_assoc,mul_div_cancel_left₀ _ he]

theorem Origin.orientation (f : Origin o) (t w : ℂ) :
    f.projection t w = turn t * target (if 0 < (f.angle t).re then -w else w) := by
  rw [projection,orient,cylinder,CylinderProjection.factor]
  unfold EscapePaths.target turn
  split <;> simp [mul_neg,neg_mul]

theorem Origin.period (f : Origin o) (t w : ℂ) (j : ℤ) :
    f.projection t (w+j) = f.projection t w := by
  rw [orientation,orientation]
  split
  · rw [neg_add,← Int.cast_neg,target_shift]
  rw [target_shift]

theorem Origin.Valid.read (h : u₁.Valid t) (hw : w ∈ u₁.band t) :
    u₁.projection t w ∈ u₁.escapingSet t ↔ u₁.inverseFatou t w ∈ u₁.external (u₁.angle t) := by
  rw [escapingSet,mem_preimage,scaled_projection]
  exact h.descend.2 _ hw

theorem Origin.Valid.abel (h : u₁.Valid t)
    (hw : w ∈ u₁.band t) (hw' : w+1 ∈ u₁.band t) :
    twist (u₁.family (u₁.angle t)) (turn (u₁.angle t)) (u₁.inverseFatou t w) =
      u₁.inverseFatou t (w+1) :=
  o.signed_step (Or.inl rfl) h.parent_based
    (ball_subset_ball o.valid.fits h.small) h.sector hw hw'

theorem Origin.Valid.size (h : u₁.Valid t) (hw : w ∈ u₁.band t) :
    turn (u₁.angle t) * u₁.inverseFatou t w / criticalValue ∈ closedBall (0:ℂ) 2 := by
  have hb : ‖turn (u₁.angle t) * u₁.inverseFatou t w‖ ≤ 1/5 :=
    o.signed_small (Or.inl rfl) h.parent_based (ball_subset_ball o.valid.fits h.small) h.sector hw
  rw [mem_closedBall_zero_iff,norm_div,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith

end LeanLibrary.EscapePaths
