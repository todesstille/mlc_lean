module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginAngle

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

open LeanLibrary.SheetVertex
theorem Selection.upper_normal (o : Selection) {h : ℂ → ℂ} (hf : Based h V)
    (ha : a ∈ ball (0:ℂ) o.scale) (hs : LiftSeam.sector a) (hp : 0 ≤ a.re) :
    ParabolicReturn.Normalized (o.restriction h V a 1) := by
  obtain ⟨_,_,_,x⟩ := o.valid.pick.data _ _ hf _ ha hs.1
    (by simpa only [abs_of_nonneg hp] using hs.2) 1 (Or.inl rfl)
  exact x.produced.2.1.normal

theorem Origin.Valid.based (h : u₁.Valid t) : Based (u₁.baseMap t) (u₁.patch t) := by
  have ha := ball_subset_ball o.valid.fits h.small
  have hf : Based Qzero univ := Or.inl ⟨rfl,rfl⟩
  unfold Origin.baseMap Origin.patch SignedFamily.base SignedFamily.coordinate
  split
  next hp => exact (o.upper_normal hf ha h.sector hp.le).based
  next hp =>
    have hv : angleMirror (u₁.angle t) ∈ ball (0:ℂ) o.scale := by
      simpa [angleMirror,mem_ball_zero_iff] using ha
    have hh : LiftSeam.sector (angleMirror (u₁.angle t)) := by
      simpa [LiftSeam.sector,angleMirror] using h.sector
    have hx := (o.upper_normal (mirror_based hf) hv hh (by simpa [angleMirror] using le_of_not_gt hp))
    exact Or.inr ⟨_,mirror_represents hx.represents,rfl⟩

theorem Origin.Valid.descend (h : u₁.Valid t) :
    PetalSaturation.Exterior (twist (u₁.baseMap t) (turn t))
      (source (u₁.patch t) t) (u₁.externalSet t) (u₁.angle t ∉ baseSet) ∧
    ∀ w ∈ OrbitComparison.band (|(u₁.angle t)⁻¹.re|-o.loss+1),
      ExteriorCylinder.project (u₁.angle t) 1 w ∈ u₁.externalSet t ↔
      u₁.inverseFatou t w ∈ ExteriorCylinder.start (u₁.angle t) := by
  have he := ExteriorCylinder.descend o.valid.pick
    (show Based Qzero univ from Or.inl ⟨rfl,rfl⟩)
    (ball_subset_ball o.valid.fits h.small) (o.valid.window h.small) h.sector
    (show SheetVertex.Sign 1 from Or.inl rfl) o.valid.margin (ExteriorCylinder.initial _)
  unfold source at he ⊢
  rw [h.turn_eq] at he
  exact he

theorem Origin.scale_map (f : Origin o) (t z : ℂ) :
    scaled t (f.localMap t z) = twist (f.baseMap t) (turn t) (scaled t z) := by
  rw [twist,scaled_input]
  unfold scaled localMap
  have h : turn t ≠ 0 := Complex.exp_ne_zero _
  have := cv_nonzero
  field_simp

theorem Origin.Valid.local_read (h : u₁.Valid t) (hz : criticalValue * z ∈ u₁.patch t) :
    z ∈ u₁.escapingSet t ↔ u₁.localMap t z ∈ u₁.escapingSet t := by
  have hv : scaled t z ∈ source (u₁.patch t) t := by
    change turn t * scaled t z ∈ u₁.patch t
    rwa [scaled_input]
  change scaled t z ∈ u₁.externalSet t ↔ scaled t (u₁.localMap t z) ∈ u₁.externalSet t
  rw [Origin.scale_map]
  exact (h.descend.1.inv _ hv).symm

theorem Origin.Valid.disk (h : u₁.Valid t) (hz : ‖z‖ < 27/8) :
    criticalValue * z ∈ u₁.patch t := by
  apply h.based.contains
  rw [mem_ball_zero_iff,norm_mul,criticalValue,norm_div,norm_neg]
  norm_num
  linarith

end LeanLibrary.EscapePaths
