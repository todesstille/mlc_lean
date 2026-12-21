module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseMotion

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


structure OriginMap (f : ℕ → Origin o) (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) : Prop where
  sheet : Sheet F D
  disks : DisksAt F D 1
  connected : IsPreconnected D
  simple : ∀ v ∈ D, Two F v
  isolated : ∀ v ∈ D, v ≠ 0 → F v ≠ 0
  small : SmallEnds F D
  family : Family F D G
  matching : OriginMatches f G
  reads : Reads F D G (fun n => (f n).escapingSet)

def FirstOutlet (f : ℕ → Origin e.selection) (Y : ℂ → ℂ) :=
  MovingOutlet Y (outlet (-e.loss)) baseAction baseExterior
    (fun n => (f n).escapingSet) (fun n => (f n).repelling) (fun n => (f n).angle)
    (fun n => (f n).offset) (f 0).direction 0

/-- All conclusions on the first upper step except the construction
of the outer loop. The parent is the full normalized quadratic. -/
theorem OriginLimit.passage (h : OriginLimit f₅ g S) :
    ∃ Y U, Repeller Qzero Y (1-e.loss) ∧ MarkedStrip.Parametrization Qzero U ∧
      FirstOutlet f₅ (outValue Y) ∧
      PassageCharts Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (normalizedCoeff Qzero) ∧
      let V := filledDomain Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
      let H := readMap Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
      ∀ {b}, BoundaryLoop V b →
        Port Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
          (normalizedCoeff Qzero) H ∧
        OriginMap f₅ H (component V) (originExtended f₅ baseAction) ∧
        ((f₅ 0).direction = 1 → EndCharts H (component V)) ∧
        ((f₅ 0).direction = -1 → EndCharts (mirror H) (flip (component V))) := by
  obtain ⟨Y,U,hy,hu,hx,hm,hr,ha⟩ := h.surface
  obtain ⟨hf,he,hg⟩ := hr.filled h (origin_fits f₅)
  refine ⟨Y,U,hy,hu,hm,hx,?_⟩
  intro V H b hb
  have hs := hx.sheet (f₅ 0).sign_direction ha (fun _ _ h' => hr.single h') hb
  have hP : Port Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
      (normalizedCoeff Qzero) (readMap Q₀ D₀ (outValue Y) (outValue U) (-e.loss)
        (f₅ 0).direction 0) :=
    ⟨hx,(f₅ 0).sign_direction,hs,fun _ _ h' => hr.single h'⟩
  obtain ⟨hd,h₂,hS,hE⟩ := base_port hP hu ha.op
    (by rw [ha.seed.deriv_eq,normalized_unit h.based]; exact one_ne_zero)
  have hv := connectedComponentIn_subset
    (filledDomain Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0) 0
  exact ⟨hP,⟨hs,hd,isPreconnected_connectedComponentIn,h₂,fun _ hv' => ha.nonzero _ (hv hv'),hS,
    ⟨fun a _ hz => hf.analytic a _ (hv hz),fun a _ hz => hf.limit a _ (hv hz)⟩,
    he,fun a _ hz => hg a _ (hv hz)⟩,hE⟩

end LeanLibrary.EscapePaths
