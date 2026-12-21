module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginProjection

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

def OriginOffset (f : ℕ → Origin o) (c : ℂ) :=
  ∀ a : ℂ, Tendsto (fun p : ℕ × ℂ => (f p.1).offset p.2) (nearby a) (𝓝 c)

def OriginOutlet (f : ℕ → Origin o) (U : ℂ → ℂ) :=
  ∀ a : ℂ, ∀ w ∈ outlet (-o.loss),
    Tendsto (fun p : ℕ × ℂ × ℂ => (f p.1).repelling p.2)
      (atTop ×ˢ 𝓝 (a,w)) (𝓝 (U w))

def OriginInlet (f : ℕ → Origin o) (U : ℂ → ℂ) :=
  ∀ a w : ℂ, 0 < w.re →
    Tendsto (fun p : ℕ × ℂ × ℂ => (f p.1).attracting p.2)
      (atTop ×ˢ 𝓝 (a,w)) (𝓝 (U w))

def OriginGerm (f : ℕ → Origin o) (F : ℂ → ℂ) :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ A : ℕ → ℂ, Tendsto A atTop (𝓝 0) →
    ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes (fun n => (f (φ n)).family (A n)) A) z (F z)

theorem OriginGerm.reflected (h : OriginGerm f₄ F) (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto a₀ atTop (𝓝 0)) (hz : z ∈ ball (0:ℂ) (1/2)) :
    Joint (changes (fun n => mirror ((f₄ (φ n)).family (a₀ n)))
      (fun n => angleMirror (a₀ n))) z (mirror F z) := by
  have hm : conj z ∈ ball (0:ℂ) (1/2) := by simpa [mem_ball_zero_iff] using hz
  have hh := (h φ hφ a₀ ht _ hm).eval (index_limit (x := z))
    (continuous_conj.continuousAt.tendsto.comp point_limit)
  simpa only [Joint,changes,← reflected_map,mirror,comp_def] using
    continuous_conj.continuousAt.tendsto.comp hh

theorem Origin.germ (f : ℕ → Origin o) : OriginGerm f Qzero := by
  intro φ _ A ha z hz
  have hb : Based Qzero univ := Or.inl ⟨rfl,rfl⟩
  have hv := (turn_deriv 0).continuousAt.tendsto.comp (ha.comp (index_limit (x := z)))
  rw [turn_jet.2.1] at hv
  have hh := hv.mul (point_limit (x := z))
  rw [one_mul] at hh
  exact (hb.analytic z (mem_univ z)).continuousAt.tendsto.comp hh

end LeanLibrary.EscapePaths
