module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalLimit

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

open LeanLibrary.AlignedReturn LeanLibrary.SignedFatouSheet

def Stage.band (f : Stage o d) (t : ℂ) :=
  OrbitComparison.band (|(f.angle t)⁻¹.re|-o.loss+1)

def Stage.projection (f : Stage o d) (t w : ℂ) :=
  turn t * cylinder (orient (f.angle t) (-1)) w

theorem Stage.scaled_projection (f : Stage o d) (t w : ℂ) :
    scaled t (f.projection t w) = ExteriorCylinder.project (f.angle t) (-1) w := by
  rw [SignedFatouSheet.formula _ _ (show SheetVertex.Sign (-1) from Or.inr rfl)]
  have he : turn t ≠ 0 := Complex.exp_ne_zero _
  rw [scaled,projection,mul_div_assoc,mul_div_cancel_left₀ _ he]

theorem Stage.orientation (f : Stage o d) (t w : ℂ) :
    f.projection t w = turn t * target (if 0 < (f.angle t).re then w else -w) := by
  rw [projection,orient,cylinder,CylinderProjection.factor]
  unfold EscapePaths.target turn
  split <;> simp only [neg_neg,mul_one,mul_neg,neg_mul]

theorem Stage.period (f : Stage o d) (t w : ℂ) (j : ℤ) :
    f.projection t (w+j) = f.projection t w := by
  rw [orientation,orientation]
  split
  · rw [target_shift]
  rw [neg_add,← Int.cast_neg,target_shift]

theorem Stage.Valid.read (h : u₀.Valid t) (hw : w ∈ u₀.band t) :
    u₀.projection t w ∈ u₀.escapingSet t ↔ u₀.inverseFatou t w ∈ u₀.external (u₀.angle t) := by
  rw [escapingSet,mem_preimage,scaled_projection]
  exact h.descend.2 _ hw

theorem Stage.Valid.same (h : u₀.Valid t) (hw : w ∈ u₀.band t) (hu : u ∈ u₀.band t)
    (hj : ∃ j : ℤ, w = u+j) :
    u₀.inverseFatou t w ∈ u₀.external (u₀.angle t) ↔
      u₀.inverseFatou t u ∈ u₀.external (u₀.angle t) := by
  obtain ⟨j,rfl⟩ := hj
  rw [← h.read hw,← h.read hu,Stage.period]

/-- Every integer in the available band tests the actual parameter,
including integers near either end. -/
theorem Stage.Valid.integer (h : u₀.Valid t) (hw : (m₀:ℂ) ∈ u₀.band t) :
    u₀.inverseFatou t m₀ ∈ u₀.external (u₀.angle t) ↔ u₀.phase t ∉ baseSet := by
  have he : u₀.projection t m₀ = turn t := by
    simpa [projection,cylinder,CylinderProjection.factor] using u₀.period t 0 m₀
  rw [← h.read hw,he,h.mark]

theorem Stage.not_zero (f : Stage o d) (t : ℂ) : (0:ℂ) ∉ f.escapingSet t := by
  have hn (w : ℂ) : criticalValue * cylinder (-1) w ≠ 0 :=
    mul_ne_zero cv_nonzero (Complex.exp_ne_zero _)
  rw [escapingSet,mem_preimage,scaled,mul_zero,zero_div,externalSet,output]
  split
  · rintro ⟨w,_,he,_⟩
    exact hn w he
  rintro ⟨w,_,he,_⟩
  exact hn w (by simpa using he)

end LeanLibrary.EscapePaths
