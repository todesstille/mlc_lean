module

public import LeanLibrary.ComplexDynamics.EscapePaths.RayLoop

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


/-- The first upper renormalization is a genuine moving sheet along
every convergent subsequence. No geometric or landing assumptions remain
on the quadratic input. Both choices of the first numerator are allowed. -/
theorem OriginLimit.first (h : OriginLimit f₅ g S) :
    ∃ Y U b, Repeller Qzero Y (1-e.loss) ∧ MarkedStrip.Parametrization Qzero U ∧
      FirstOutlet f₅ (outValue Y) ∧
      let V := filledDomain Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
      let H := readMap Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
      Port Q₀ D₀ (outValue Y) (outValue U) (-e.loss) (f₅ 0).direction 0
        (normalizedCoeff Qzero) H ∧
      OriginMap f₅ H (component V) (originExtended f₅ baseAction) ∧
      ((f₅ 0).direction = 1 → EndCharts H (component V)) ∧
      ((f₅ 0).direction = -1 → EndCharts (mirror H) (flip (component V))) ∧
      BoundaryLoop (component V) b ∧
      LogMotion (fun n => (f₅ n).escapingSet) b (still b) ∧
      ∀ t, ∃ w ∈ outlet (-e.loss), outValue Y w ∈ baseRay ∧ b t = (f₅ 0).direction*w := by
  obtain ⟨Y,U,hy,hu,hm,hx,hb⟩ := h.passage
  obtain ⟨b,hl,hr,ht⟩ := hm.loop hx hu
  obtain ⟨hp,hf,h₁,h₂⟩ := hb hl
  exact ⟨Y,U,b,hy,hu,hm,hp,hf,h₁,h₂,
    ⟨hl.1,hl.2,fun t hz => hl.3 t (connectedComponentIn_subset _ _ hz)⟩,hr,ht⟩

theorem StageLimit.upper {f : ℕ → Stage o 1} (h : StageLimit f g S) :
    ∃ (φ : ℕ → ℕ) (g' : ℂ → ℂ) (S' : Set ℂ), StrictMono φ ∧
      StageLimit (f ∘ φ) g S ∧ OriginLimit (fun n => ⟨f (φ n)⟩) g' S' := by
  obtain ⟨φ,g',S',hφ,hb,hm,hf⟩ := Origin.local_limit
    (f₄ := fun n => ⟨f n⟩) h.large
  have hh := h.along hφ.tendsto_atTop
  exact ⟨φ,g',S',hφ,hh,hh.large,hh.signs,hb,hm,hf⟩

end LeanLibrary.EscapePaths
