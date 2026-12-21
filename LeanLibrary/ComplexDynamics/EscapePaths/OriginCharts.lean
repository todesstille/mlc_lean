module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginLeft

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

theorem OriginLimit.repeller (h : OriginLimit f₅ g₂ S₂) (hp : OriginGerm f₅ F) (hb : Based F S) :
    ∃ g, Repeller F g (1-e.loss) ∧ (∃ w, Tendsto (fun n : ℕ => g (w-n)) atTop (𝓝 0)) ∧
      OriginOutlet f₅ (outValue g) := by
  rcases (f₅ 0).sign_direction.symm with hs|hs
  · obtain ⟨U,hu⟩ := RegularOrbit.reference_exists hb.base
    obtain ⟨g,hg⟩ := canonical_exists e hb hu
    exact ⟨g,hg.repeller,hg.access hb,h.right_outlet hs hp hb hu hg⟩
  have hh := mirror_based hb
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists hh.base
  obtain ⟨g,hg⟩ := canonical_exists e hh hu
  obtain ⟨w,hw⟩ := hg.access hh
  exact ⟨mirror g,mirror_repeller hg.repeller,⟨_,mirror_access hw⟩,
    by rw [out_mirror]; exact h.left_outlet hs hp hb hu hg⟩

theorem OriginLimit.inlet (h : OriginLimit f₅ g₂ S₂) (hp : OriginGerm f₅ F) (hb : Based F S) :
    ∃ U, MarkedStrip.Parametrization F U ∧ OriginInlet f₅ (outValue U) := by
  rcases (f₅ 0).sign_direction.symm with hs|hs
  · obtain ⟨U,hu⟩ := RegularOrbit.reference_exists hb.base
    exact ⟨U,hu.toParametrization,h.right_inlet hs hp hb hu⟩
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists (mirror_based hb).base
  exact ⟨mirror U,mirror_param hu.toParametrization,
    by rw [out_mirror]; exact h.left_inlet hs hp hb hu⟩

end LeanLibrary.EscapePaths
