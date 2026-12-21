module

public import LeanLibrary.ComplexDynamics.EscapePaths.LastParameter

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

/-- The factor on the cylinder changes both the source coordinate and
the marked value. The latter is exactly turn t. -/
def scaled (t z : ℂ) : ℂ := criticalValue * z / turn t

def Stage.externalSet (f : Stage o d) (t : ℂ) : Set ℂ :=
  let a := f.angle t
  output o.strip (f.family a) (f.domain a) a (-1) (f.external a)

def Stage.escapingSet (f : Stage o d) (t : ℂ) := scaled t ⁻¹' f.externalSet t

def Stage.inverseFatou (f : Stage o d) (t : ℂ) :=
  let a := f.angle t
  surface o.strip (f.family a) (f.domain a) a (-1)

def Stage.baseMap (f : Stage o d) (t : ℂ) :=
  let a := f.angle t
  SignedFamily.base o.restriction (f.family a) (f.domain a) a (-1)

def Stage.patch (f : Stage o d) (t : ℂ) :=
  let a := f.angle t
  SignedFamily.coordinate o.restriction (f.family a) (f.domain a) a (-1) '' domainV

theorem Stage.Valid.descend (h : u₀.Valid t) :
    PetalSaturation.Exterior (twist (u₀.baseMap t) (turn t))
      (source (u₀.patch t) t) (u₀.externalSet t) (u₀.phase t ∉ baseSet) ∧
    ∀ w ∈ OrbitComparison.band (|(u₀.angle t)⁻¹.re|-o.loss+1),
      ExteriorCylinder.project (u₀.angle t) (-1) w ∈ u₀.externalSet t ↔
      u₀.inverseFatou t w ∈ u₀.external (u₀.angle t) := by
  have ha := ball_subset_ball (half_le_self o.valid.radius.pos.le) h.small
  have he := ExteriorCylinder.descend o.valid.pick (u₀.control.model.disk.based _ ha)
    (ball_subset_ball o.valid.fits h.small) (o.valid.window h.small) h.sector
    (show SheetVertex.Sign (-1) from Or.inr rfl) o.valid.margin (u₀.control.escape _ ha)
  unfold source at he ⊢
  rw [h.turn_eq] at he
  rw [u₀.physical_eq]
  exact he

theorem Stage.Valid.mark (h : u₀.Valid t) :
    turn t ∈ u₀.escapingSet t ↔ u₀.phase t ∉ baseSet := by
  change criticalValue * turn t / turn t ∈ u₀.externalSet t ↔ _
  rw [mul_div_cancel_right₀ _ (show turn t ≠ 0 from Complex.exp_ne_zero _)]
  exact h.descend.1.mark

theorem Stage.iff_escape (hf : Divergent (fun n => (f₀ n).toFrame)) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ t : ℂ, ‖t‖ ≤ L →
      (t ∈ escaping (fun n => (f₀ n).escapingSet) n ↔ (f₀ n).phase t ∉ baseSet) := by
  filter_upwards [Stage.parameters hf L] with n hn t ht using (hn t ht).1.mark

theorem Stage.physical (hf : Divergent (fun n => (f₀ n).toFrame)) :
    Physical (fun n => (f₀ n).escapingSet) (fun n => (f₀ n).phase) := by
  apply hf.physical (target_pos o.valid.radius.pos)
  intro L
  filter_upwards [Stage.iff_escape hf L] with n hn z hz hb using (hn z hb).mp hz

end LeanLibrary.EscapePaths
