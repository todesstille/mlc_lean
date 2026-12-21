module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseLogPath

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


theorem outlet_earlier (hw : w ∈ outlet L) (n : ℕ) :
    w-((n+1:ℕ):ℂ) ∈ outlet (L-1) := by
  change w.re < L at hw
  change (w-((n+1:ℕ):ℂ)).re < L-1
  rw [sub_re,natCast_re,Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n]

theorem PassageCharts.left_drift (h : PassageCharts F D Y U L A₀) (hk : IsCompact K)
    (hu : K ⊆ outlet L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ K,
      ‖reverseTime A₀ (Y (w-((n+1:ℕ):ℂ))) - n‖ ≤ ε*n := by
  refine uniform_drift (T := fun n w => reverseTime A₀ (Y (w-((n+1:ℕ):ℂ)))) ?_ hk he ?_
  · intro n
    exact (continuousOn_const.mul (h.outgoing.continuousOn.comp
      ((continuous_id.sub continuous_const).continuousOn)
      (fun _ hw => outlet_sub (hu hw) _))).inv₀ (fun _ hw =>
        mul_ne_zero h.drift.1 (h.avoids_zero (outlet_earlier (hu hw) n)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp h.drift.2 _ (half_pos he))
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (h.small_left hk hr)] with n hn z hz
  have hh := hb (show Y (z-((n+2:ℕ):ℂ)) ∈ ball 0 r ∩ {0}ᶜ from
    ⟨mem_ball_zero_iff.mpr (hn z hz).2,h.avoids_zero (outlet_earlier (hu hz) (n+1))⟩)
  have ht : F (Y (z-((n+2:ℕ):ℂ))) = Y (z-((n+1:ℕ):ℂ)) :=
    (h.backward (hu hz)).step (n+1)
  rw [← dist_eq_norm,← ht]
  exact le_of_lt hh

theorem PassageCharts.clear (h : PassageCharts F D Y U L A₀)
    (hi : InvariantArc F D q σ) (hk : IsCompact K) (hu : K ⊆ outlet L) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ K, Y (w-((n+1:ℕ):ℂ)) ∉ range q := by
  obtain ⟨M,hm⟩ := hi.bounded h.drift
  filter_upwards [h.left_drift hk hu (half_pos one_pos),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2*M))] with n hn ht w hw hx
  have hh := (abs_le.mp ((abs_re_le_norm _).trans (hn _ hw))).1
  rw [sub_re,natCast_re] at hh
  change 2*M < (n:ℝ) at ht
  linarith [hm _ hx]

end LeanLibrary.EscapePaths
