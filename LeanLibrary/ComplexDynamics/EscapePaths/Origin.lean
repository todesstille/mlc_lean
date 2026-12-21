module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseCharts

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


/-- The upper step producing the parent of the first lower step. Its
phase is an exact fraction and its logarithmic offset vanishes. -/
structure Origin (o : Selection) where
  child : Stage o 1

def Origin.digit (f : Origin o) := digitOf (f.child.ang 0)
def Origin.direction (f : Origin o) : ℂ := -((f.child.ang 0).num:ℂ)
def Origin.angle (f : Origin o) (t : ℂ) := ((f.digit:ℂ) - t)⁻¹
def Origin.width (f : Origin o) := |(f.digit:ℝ)|/4
def Origin.Room (f : Origin o) : Prop := 0 < f.width ∧ (o.radius/2)⁻¹ < f.width

theorem Origin.absolute (f : Origin o) :
    |(f.digit:ℝ)| = ((f.child.ang 0).den:ℝ) :=
  absolute_digit (f.child.signed 0 (by decide))

theorem Origin.sign_direction (f : Origin o) : f.direction = 1 ∨ f.direction = -1 := by
  rcases f.child.signed 0 (by decide) with h|h <;> norm_num [direction,h]

theorem Origin.digit_eq (f : Origin o) :
    (f.digit:ℂ) = -f.direction * ((f.child.ang 0).den:ℂ) := by
  simp [digit,digitOf,direction]

def Origin.baseMap (f : Origin o) (t : ℂ) :=
  SignedFamily.base o.restriction Qzero univ (f.angle t) 1

def Origin.patch (f : Origin o) (t : ℂ) :=
  SignedFamily.coordinate o.restriction Qzero univ (f.angle t) 1 '' domainV

def Origin.externalSet (f : Origin o) (t : ℂ) :=
  output o.strip Qzero univ (f.angle t) 1 (ExteriorCylinder.start (f.angle t))

def Origin.escapingSet (f : Origin o) (t : ℂ) := scaled t ⁻¹' f.externalSet t

def Origin.inverseFatou (f : Origin o) (t : ℂ) :=
  surface o.strip Qzero univ (f.angle t) 1

theorem Origin.identify (f : Origin o) :
    f.child.family = f.baseMap ∧ f.child.domain = f.patch ∧
    f.child.coordinate = f.angle ∧ f.child.external = f.externalSet := by
  have hh := f.child.generated
  rw [unit_history,ite_eq_left rfl] at hh
  have hv := generated_unique hh (.push .start_family (Or.inl rfl)
    (generated_large f.child.generated 0 (by decide)))
  have h : parameter (fun _ => Qzero) o.radius 1 (digitOf (f.child.ang 0)) = f.angle := by
    funext t
    rw [parameter,ite_eq_left rfl]
    rfl
  rw [h] at hv
  exact hv

theorem Origin.escape (f : Origin o) : f.child.parentExternal = f.escapingSet := by
  unfold Stage.parentExternal
  rw [f.identify.2.2.2]
  rfl

def Origin.localMap (f : Origin o) (t z : ℂ) : ℂ :=
  turn t * (f.baseMap t (criticalValue * z) / criticalValue)

theorem Origin.action (f : Origin o) : f.child.parentMap = uncurry f.localMap := by
  unfold Stage.parentMap
  rw [f.identify.1]
  rfl

end LeanLibrary.EscapePaths
