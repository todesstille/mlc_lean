module

public import LeanLibrary.ComplexDynamics.EscapePaths.ShiftBounds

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


theorem signed_translate (hs : s = 1 ∨ s = -1) (w : ℂ) (k : ℤ) :
    target (s*(w+k)) = target (s*w) := by
  rcases hs with rfl|rfl
  · simpa only [one_mul] using target_shift w k
  rw [neg_one_mul,neg_one_mul,neg_add,← Int.cast_neg,target_shift]

theorem shift_read (hb : Based F S) (hi : LiftIncrement.Input F a)
    (he : PetalSaturation.Saturated (twist F (turn a)) (source S a) D)
    (hv : v ≠ 0) (hh : Shift F a m₁ v w) : v ∈ D ↔ w ∈ D := by
  rcases le_total 0 m₁ with hk|hk
  · exact (he.travel (trip_travel hb hi (hh.forward hi
      (m := m₁.toNat) (Int.toNat_of_nonneg hk).symm) hv)).symm
  exact he.travel (trip_travel hb hi (hh.symm.forward hi
    (m := (-m₁).toNat) (Int.toNat_of_nonneg (neg_nonneg.mpr hk)).symm) (hh.ne hb hi hv))

theorem cone_read (h : SignedCone F a U X R H₀) (hb : Based F S)
    (he : PetalSaturation.Saturated (twist F (turn a)) (source S a) D)
    (hs : s = 1 ∨ s = -1)
    (hu : ∀ w ∈ LocalShift.entry H₀, U w ∈ D ↔ turn t * target (s*w) ∈ K)
    (hz : z ∈ cone H₀) :
    turn a * X z / criticalValue ∈ scaled a ⁻¹' D ↔ turn t * target (s*z) ∈ K := by
  obtain ⟨k,hl,hr⟩ := cut z
  have hw := in_entry hz hl hr
  rw [mem_preimage,scaled,mul_div_cancel₀ _ cv_nonzero,mul_div_cancel_left₀ _
    (show turn a ≠ 0 from Complex.exp_ne_zero _),shift_read hb h.input he (h.nz _ hz)
      (h.shift z hz k hw),hu _ hw,signed_translate hs]


theorem Stage.cone_test (hr : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width)
    (h : SignedCone (u₀.family (u₀.angle t)) (u₀.angle t) (u₀.inverseFatou t) X
      (|(u₀.angle t)⁻¹.re|-o.loss+1) H₀) (hz : z ∈ cone H₀) :
    turn (u₀.angle t)*X z/criticalValue ∈ u₀.parentExternal (u₀.angle t) ↔
      turn t * target (u₀.direction*z) ∈ u₀.escapingSet t := by
  have hh := hr.valid ht
  apply cone_read h hh.parent_based hh.parent.inv u₀.sign_direction _ hz
  intro w hw
  have hb : w ∈ u₀.band t := ⟨hw.1.le,hw.2.1.le.trans h.width⟩
  rw [← hh.read hb,Stage.orientation]
  change turn t * target (u₀.clock t w) ∈ _ ↔ _
  rw [(hr.forward ht).2]

theorem Origin.cone_test (hr : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width)
    (h : SignedCone (u₁.family (u₁.angle t)) (u₁.angle t) (u₁.inverseFatou t) X
      (|(u₁.angle t)⁻¹.re|-o.loss+1) H₀) (hz : z ∈ cone H₀) :
    turn (u₁.angle t)*X z/criticalValue ∈ u₁.parentExternal (u₁.angle t) ↔
      turn t * target (u₁.direction*z) ∈ u₁.escapingSet t := by
  have hh := hr.valid ht
  apply cone_read h hh.parent_based (ExteriorCylinder.initial _).inv u₁.sign_direction _ hz
  intro w hw
  have hb : w ∈ u₁.band t := ⟨hw.1.le,hw.2.1.le.trans h.width⟩
  change u₁.inverseFatou t w ∈ u₁.external (u₁.angle t) ↔ _
  rw [← hh.read hb,Origin.orientation]
  change turn t * target (u₁.clock t w) ∈ _ ↔ _
  rw [(hr.forward ht).2]

end LeanLibrary.EscapePaths
