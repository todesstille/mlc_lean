module

public import LeanLibrary.ComplexDynamics.EscapePaths.MovingCones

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


theorem Stage.eventually_steep (hf : Divergent (fun n => (f₀ n).toFrame))
    (hρ : 0 < ρ) (a : ℂ) :
    ∀ᶠ p in nearby a, |((f₀ p.1).angle p.2)⁻¹.im| ≤ ρ*|((f₀ p.1).angle p.2)⁻¹.re| := by
  let M := 2*lossR o.radius + (‖a‖+1)
  have he := (Stage.long_flight hf a).eventually (eventually_ge_atTop (M/ρ))
  filter_upwards [Stage.eventually_room hf a,he,tendsto_snd.eventually
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖a‖)))] with p hp hl ht
  have hm := (div_le_iff₀ hρ).mp hl
  change M ≤ ((f₀ p.1).flight p.2).re*ρ at hm
  rw [(hp.1.forward hp.2).1,mul_comm] at hm
  apply le_trans _ hm
  have hh := hp.1.pair hp.2
  have hs : ((f₀ p.1).angle p.2)⁻¹.im =
      ((f₀ p.1).offset p.2).im + p.2.im := by simp [offset]
  rw [hs]
  exact (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans hh.2)
    ((abs_im_le_norm _).trans (le_of_lt ht)))

theorem Origin.eventually_steep (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (hρ : 0 < ρ) (a : ℂ) :
    ∀ᶠ p in nearby a, |((f₄ p.1).angle p.2)⁻¹.im| ≤ ρ*|((f₄ p.1).angle p.2)⁻¹.re| := by
  have he := (Origin.long_flight hf a).eventually (eventually_ge_atTop ((‖a‖+1)/ρ))
  filter_upwards [Origin.eventually_room hf a,he,tendsto_snd.eventually
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖a‖)))] with p hp hl ht
  have hm := (div_le_iff₀ hρ).mp hl
  change ‖a‖+1 ≤ ((f₄ p.1).flight p.2).re*ρ at hm
  rw [(hp.1.forward hp.2).1,mul_comm] at hm
  apply le_trans _ hm
  rw [recip,sub_im,intCast_im,zero_sub,abs_neg]
  exact (abs_im_le_norm _).trans (le_of_lt ht)

end LeanLibrary.EscapePaths
