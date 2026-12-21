module

public import LeanLibrary.ComplexDynamics.EscapePaths.MovingSection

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


def projectedSection (Zₙ : ℕ → ℂ × ℂ → ℂ) (s : ℂ) (B₁ : ℕ → ℂ → ℂ)
    (n : ℕ) (p : ℂ × ℂ) :=
  target (s * Zₙ n p + B₁ n p.1)

theorem MovingSection.project (h : MovingSection G Tₙ E B k Z V Zₙ)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hz : z ∈ V) (hw : Z z ∈ outlet L) (a : ℂ) :
    Flow (a,z) (projectedSection Zₙ s B₁) (tipProjection Z s c z) ∧
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), p.2.2 ∈ E p.1 (B p.1 p.2.1) →
      projectedSection Zₙ s B₁ p.1 p.2 ∈ E₁ p.1 p.2.1 := by
  have hh := h.chart a z hz
  have hb := Flow.cast (ho.offset a) (ho.shift a) z
  refine ⟨⟨?_,(target_analytic _).continuousAt.tendsto.comp
    ((hh.lim.const_mul s).add hb.lim)⟩,?_⟩
  · filter_upwards [hh.hol,hb.hol] with p hp ht
    exact (target_analytic _).comp (f := fun q => s * Zₙ p.1 q + B₁ p.1 q.1)
      ((analyticAt_const.fun_mul hp).fun_add ht)
  filter_upwards [h.steps a z hz,((phase_flow a z).pair hh).eventually (ho.read a _ hw)]
    with p hp ht using fun hx => ht (hp.2.mpr hx)

structure TipMotion (Y : ℂ → ℂ) (V : Set ℂ) (Yₙ : ℕ → ℂ × ℂ → ℂ)
    (E E₁ : ℕ → ℂ → Set ℂ) (B : ℕ → ℂ → ℂ) : Prop where
  chart : ∀ a z, z ∈ V → Flow (a,z) Yₙ (Y z)
  read : ∀ a z, z ∈ V → ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
    p.2.2 ∈ E p.1 (B p.1 p.2.1) → Yₙ p.1 p.2 ∈ E₁ p.1 p.2.1

theorem TipSection.motion (h : TipSection F D Y L Z v δ k)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hs : F 0 = 0) (hg : RootFamily 0 F D G) (hr : Reads F D G E) (hv : v ≠ 0) :
    ∃ r > 0, r ≤ δ ∧ ∃ Zₙ, MovingSection G Tₙ E B k Z (ball v r) Zₙ ∧
      TipMotion (tipProjection Z s c) (ball v r) (projectedSection Zₙ s B₁) E E₁ B := by
  obtain ⟨r,hr,hδ,Zₙ,hm⟩ := h.move ho hs hg hr hv
  have hh (a z : ℂ) (hz : z ∈ ball v r) := hm.project ho hz
    (h.inside (ball_subset_ball hδ hz)) a
  exact ⟨r,hr,hδ,Zₙ,hm,fun a z hz => (hh a z hz).1,fun a z hz => (hh a z hz).2⟩

end LeanLibrary.EscapePaths
