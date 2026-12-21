module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseHighLifts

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

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}


structure ProjectedFlow (Wₙ : ℕ → ℂ × ℂ → ℂ) (V : Set ℂ) (U : ℂ → ℂ) (a : ℂ) : Prop where
  regular : ∀ z ∈ V, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), AnalyticAt ℂ (Wₙ p.1) p.2
  projects : ∀ z ∈ V, Tendsto (target ∘ uncurry Wₙ) (atTop ×ˢ 𝓝 (a,z)) (𝓝 (U z))

theorem ProjectedFlow.ratio (h : ProjectedFlow Wₙ V U a)
    (hc : IsCompact K) (hk : K ⊆ V) (hu : AnalyticOnNhd ℂ U V)
    (hn : ∀ z ∈ V, U z ≠ 0) (hδ : 0 < δ) :
    ∀ᶠ p in nearby a, ContinuousOn (frozen Wₙ p.1 p.2) K ∧
      ∀ z ∈ K, ‖target (Wₙ p.1 (p.2,z))/U z - 1‖ < δ := by
  have he (z) (hz : z ∈ K) : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
      AnalyticAt ℂ (Wₙ p.1) p.2 ∧ ‖target (Wₙ p.1 p.2)/U p.2.2-1‖ < δ := by
    have ht : Tendsto (fun p : ℕ × ℂ × ℂ => U p.2.2) (atTop ×ˢ 𝓝 (a,z)) (𝓝 (U z)) :=
      (hu z (hk hz)).continuousAt.tendsto.comp (continuousAt_snd.tendsto.comp tendsto_snd)
    have hh := (((h.projects z (hk hz)).div ht (hn _ (hk hz))).sub_const 1).norm
    rw [div_self (hn _ (hk hz)),sub_self,norm_zero] at hh
    exact (h.regular _ (hk hz)).and (hh.eventually (gt_mem_nhds hδ))
  have hh := near_compact (a := a) hc (P := fun p =>
    AnalyticAt ℂ (Wₙ p.1) p.2 ∧ ‖target (Wₙ p.1 p.2)/U p.2.2-1‖ < δ) he
  filter_upwards [hh] with p hp
  refine ⟨?_,fun z hz => (hp _ hz).2⟩
  intro z hz
  exact ((hp _ hz).1.comp (f := fun z => (p.2,z))
    (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt

end LeanLibrary.EscapePaths
