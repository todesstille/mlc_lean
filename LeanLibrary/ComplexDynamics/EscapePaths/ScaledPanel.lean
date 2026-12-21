module

public import LeanLibrary.ComplexDynamics.EscapePaths.PanelReflection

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


def compactZone := closedBall (0:ℂ) 2

def magnify (a z : ℂ) := turn a * z / criticalValue

theorem magnify_mem (ha : ‖turn a‖ ≤ 2) (hz : z ∈ FixedPointSplitting.localDisk) :
    magnify a z ∈ compactZone := by
  have hh := mem_ball_zero_iff.mp hz
  change ‖z‖ < (1:ℝ)/1000000/4 at hh
  rw [compactZone,mem_closedBall_zero_iff,magnify,norm_div,norm_mul,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg z)]

theorem scaled_trip (hf : ∀ z ∈ compactZone, g z = turn a * normalizeValue F z)
    (ht : Trip F a k v p) (ha : ‖turn a‖ ≤ 2) :
    History g compactZone (magnify a v) (magnify a p) k ∧ magnify a p ∈ compactZone := by
  have he (i : ℕ) (hi : i ≤ k) :
      g^[i] (magnify a v) = magnify a ((twist F (turn a))^[i] v) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih (by omega),
        hf _ (magnify_mem ha (ht.stays i (by omega)))]
      unfold normalizeValue magnify twist
      rw [mul_div_cancel₀ _ cv_nonzero,mul_div_assoc]
  refine ⟨⟨fun i hi => ?_,by rw [he k le_rfl,ht.last]⟩,magnify_mem ha ht.terminal⟩
  rw [he i hi.le]
  exact magnify_mem ha (ht.stays i hi.le)

theorem History.snoc {y : ℂ} (h : History F D v p k) (hp : p ∈ D) (he : F p = y) :
    History F D v y (k+1) := by
  refine ⟨?_,by rw [iterate_succ_apply',h.value,he]⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
  · exact h.inside _ hh
  rwa [h.value]

end LeanLibrary.EscapePaths
