module

public import LeanLibrary.ComplexDynamics.EscapePaths.SharedChoice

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


/-- Only compact germ convergence on the disk of radius 1/2 is used
for the two limiting Fatou parametrizations. -/
def ParentGerm (f : ℕ → Stage o d) (F : ℂ → ℂ) :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ A : ℕ → ℂ, Tendsto A atTop (𝓝 0) →
    ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes (fun n => (f (φ n)).family (A n)) A) z (F z)

theorem Parent.germ (h : ∀ n, Parent (f₀ n) (f₁ n)) (hp : StageLimit f₀ g S) :
    ParentGerm f₁ g := by
  intro φ hφ A ha z hz
  have he := (hp.along hφ).rotated ha 0 hz
  simpa only [zero_add,comp_apply,(h _).family] using he

theorem ParentGerm.reflected (h : ParentGerm f₀ F) (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto a₀ atTop (𝓝 0)) (hz : z ∈ ball (0:ℂ) (1/2)) :
    Joint (changes (fun n => mirror ((f₀ (φ n)).family (a₀ n)))
      (fun n => angleMirror (a₀ n))) z (mirror F z) := by
  have hm : conj z ∈ ball (0:ℂ) (1/2) := by simpa [mem_ball_zero_iff] using hz
  have hh := (h φ hφ a₀ ht _ hm).eval (index_limit (x := z))
    (continuous_conj.continuousAt.tendsto.comp point_limit)
  simpa only [Joint,changes,← reflected_map,mirror,comp_def] using
    continuous_conj.continuousAt.tendsto.comp hh

theorem Stage.Valid.parent_based (h : u₀.Valid t) :
    Based (u₀.family (u₀.angle t)) (u₀.domain (u₀.angle t)) :=
  u₀.control.model.disk.based _ (ball_subset_ball (half_le_self o.valid.radius.pos.le) h.small)

theorem Stage.long_flight (hf : Divergent (fun n => (f₀ n).toFrame)) (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ => ((f₀ p.1).flight p.2).re) (nearby a) atTop :=
  tendsto_atTop_mono' _ ((Stage.eventually_room hf a).mono fun _ hp => hp.1.long hp.2)
    ((Stage.growing hf).comp tendsto_fst)

end LeanLibrary.EscapePaths
