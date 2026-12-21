module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhysicalTest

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

open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex

theorem Selection.normal (o : Selection) {h : ℂ → ℂ} (hf : Based h V)
    (ha : a ∈ ball (0:ℂ) o.scale) (hs : LiftSeam.sector a) (hp : 0 ≤ a.re) :
    ParabolicReturn.Normalized (o.restriction h V a (-1)) := by
  obtain ⟨_,_,_,x⟩ := o.valid.pick.data _ _ hf _ ha hs.1
    (by simpa only [abs_of_nonneg hp] using hs.2) (-1) (Or.inr rfl)
  exact x.produced.2.1.normal

theorem Stage.Valid.based (h : u₀.Valid t) : Based (u₀.baseMap t) (u₀.patch t) := by
  have ha := ball_subset_ball o.valid.fits h.small
  have hf := u₀.control.model.disk.based _ (ball_subset_ball
    (half_le_self o.valid.radius.pos.le) h.small)
  unfold Stage.baseMap Stage.patch SignedFamily.base SignedFamily.coordinate
  dsimp only
  split
  next hp => exact (o.normal hf ha h.sector hp.le).based
  next hp =>
    have hv : angleMirror (u₀.angle t) ∈ ball (0:ℂ) o.scale := by
      simpa [angleMirror,mem_ball_zero_iff] using ha
    have hh : LiftSeam.sector (angleMirror (u₀.angle t)) := by
      simpa [LiftSeam.sector,angleMirror] using h.sector
    have hx := (o.normal (mirror_based hf) hv hh (by simpa [angleMirror] using le_of_not_gt hp))
    exact Or.inr ⟨_,mirror_represents hx.represents,rfl⟩

def Stage.localMap (f : Stage o d) (t z : ℂ) : ℂ :=
  turn t * (f.baseMap t (criticalValue * z) / criticalValue)

theorem cv_nonzero : criticalValue ≠ 0 := by norm_num [criticalValue]

theorem scaled_input (t z : ℂ) : turn t * scaled t z = criticalValue * z := by
  unfold scaled
  have h : turn t ≠ 0 := Complex.exp_ne_zero _
  field_simp

theorem Stage.scale_map (f : Stage o d) (t z : ℂ) :
    scaled t (f.localMap t z) = twist (f.baseMap t) (turn t) (scaled t z) := by
  rw [twist,scaled_input]
  unfold scaled localMap
  have h : turn t ≠ 0 := Complex.exp_ne_zero _
  have := cv_nonzero
  field_simp

theorem Stage.Valid.local_read (h : u₀.Valid t) (hz : criticalValue * z ∈ u₀.patch t) :
    z ∈ u₀.escapingSet t ↔ u₀.localMap t z ∈ u₀.escapingSet t := by
  have hv : scaled t z ∈ source (u₀.patch t) t := by
    change turn t * scaled t z ∈ u₀.patch t
    rwa [scaled_input]
  change scaled t z ∈ u₀.externalSet t ↔ scaled t (u₀.localMap t z) ∈ u₀.externalSet t
  rw [Stage.scale_map]
  exact (h.descend.1.inv _ hv).symm

theorem Stage.Valid.disk (h : u₀.Valid t) (hz : ‖z‖ < 27/8) :
    criticalValue * z ∈ u₀.patch t := by
  apply h.based.contains
  rw [mem_ball_zero_iff,norm_mul,criticalValue,norm_div,norm_neg]
  norm_num
  linarith

end LeanLibrary.EscapePaths
