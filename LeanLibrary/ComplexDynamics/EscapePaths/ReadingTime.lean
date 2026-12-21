module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadingGlue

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

/-- The reversal on the left sector acts on both logarithms. -/
def Stage.clock (f : Stage o d) (t w : ℂ) : ℂ :=
  if 0 < (f.angle t).re then w else -w

theorem Stage.Valid.read_log (h : u₀.Valid t) (hw : w ∈ u₀.band t) {j : ℤ}
    (hu : u₀.clock t w = u+t+j) :
    target u ∈ u₀.escapingSet t ↔ u₀.inverseFatou t w ∈ u₀.external (u₀.angle t) := by
  rw [← h.read hw,Stage.orientation,← show u₀.clock t w =
    (if 0 < (u₀.angle t).re then w else -w) from rfl,hu,target_shift]
  have he : turn t * target (u+t) = target u := by
    rw [target,target,turn,turn,turn,← Complex.exp_add,← mul_add]
    congr 2
    ring
  rw [he]

/-- A finite identification in the parent is sufficient for reading
an orbit step in the child. No relation between the two times is imposed. -/
theorem Stage.Valid.translate (h : u₀.Valid t) (hw : w ∈ u₀.band t)
    (hv : v ∈ u₀.band t) {j k : ℤ} {y : ℂ} (hu : u₀.clock t w = u+t+j)
    (hy : u₀.clock t v = y+k)
    (he : u₀.inverseFatou t w ∈ u₀.external (u₀.angle t) ↔
      u₀.inverseFatou t v ∈ u₀.external (u₀.angle t)) :
    target u ∈ u₀.escapingSet t ↔ turn t * target y ∈ u₀.escapingSet t := by
  have hc : u₀.projection t v = turn t * target y := by
    rw [Stage.orientation]
    change turn t * target (u₀.clock t v) = _
    rw [hy,target_shift]
  rw [h.read_log hw hu,he,← h.read hv,hc]

theorem Stage.Valid.parent (h : u₀.Valid t) :
    PetalSaturation.Exterior
      (twist (u₀.family (u₀.angle t)) (turn (u₀.angle t)))
      (source (u₀.domain (u₀.angle t)) (u₀.angle t)) (u₀.external (u₀.angle t))
      (u₀.phase t ∉ baseSet) := by
  rw [Stage.physical_eq]
  exact u₀.control.escape _ (ball_subset_ball (half_le_self o.valid.radius.pos.le) h.small)

theorem Stage.Valid.finite (h : u₀.Valid t) (hw : w ∈ u₀.band t)
    (hv : v ∈ u₀.band t) {j k : ℤ} {y : ℂ} (hu : u₀.clock t w = u+t+j)
    (hy : u₀.clock t v = y+k)
    (he : let a := u₀.angle t
          related (twist (u₀.family a) (turn a)) (source (u₀.domain a) a)
            (u₀.inverseFatou t w) (u₀.inverseFatou t v)) :
    target u ∈ u₀.escapingSet t ↔ turn t * target y ∈ u₀.escapingSet t := by
  apply h.translate hw hv hu hy
  obtain ⟨i,j,hi,hj,he⟩ := he
  rw [← h.parent.inv.orbit hi,← h.parent.inv.orbit hj,he]

/-- Equation (5) with the actual integer offsets. No upper bound
on either clock, their difference, or the imaginary part is used. -/
theorem Stage.Valid.transit (h : u₀.Valid t) (ha : 0 < (u₀.angle t).re)
    {τ Δ ℓ H : ℂ} {L J₀ : ℤ} (he : τ + Δ - t = -(u₀.digit:ℂ))
    (hw : τ + ℓ - L ∈ u₀.band t) (hv : H - L + J₀ ∈ u₀.band t)
    (hx : u₀.inverseFatou t (τ + ℓ - L) ∈ u₀.external (u₀.angle t) ↔
      u₀.inverseFatou t (H - L + J₀) ∈ u₀.external (u₀.angle t)) :
    target (ℓ-Δ) ∈ u₀.escapingSet t ↔ turn t * target H ∈ u₀.escapingSet t := by
  apply h.translate hw hv (j := -u₀.digit-L) (k := J₀-L) _ _ hx
  · rw [clock,ite_eq_left ha,Int.cast_sub,Int.cast_neg,← he]
    ring
  rw [clock,ite_eq_left ha,Int.cast_sub]
  ring

end LeanLibrary.EscapePaths
