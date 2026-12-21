module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopMargin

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


def flightSpan (B : ℕ → ℂ → ℂ) (δ : ℝ) (n : ℕ) (z : ℂ) := (B n z).re - δ

theorem Margins.interior (h : Margins C B₁ i l₀ L δ K)
    (hf : FlightClock Dₙ B B₁) (ha : a ∈ K) (M : ℝ) :
    ∀ᶠ p in nearby a, ∀ x ∈ Icc M (stripLength Dₙ l₀ i p.1-M),
      entryTime C l₀ p.1 x p.2 ∈ insideBand (flightSpan B δ p.1 p.2) (L+M) := by
  filter_upwards [h a ha,hf a] with p hp ht x hx
  have hb := (hp (stripLength Dₙ l₀ i p.1-x)).2
  have he := entryTime_last ht C l₀ i (stripLength Dₙ l₀ i p.1-x)
  rw [sub_sub_cancel] at he
  refine ⟨by linarith [hx.1,(hp x).1],?_⟩
  rw [he,add_re,flightSpan]
  linarith [hx.2]

def onStrip (Yₙ : ℕ → ℂ × ℂ → ℂ) (C : ℕ → J → ℂ → ℂ)
    (j : ℤ) (n : ℕ) (x : ℝ) (z : ℂ) :=
  Yₙ n (z,entryTime C j n x z)

theorem TraceBand.interior (h : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E)
    (hc : LogMotion E b C) (hf : FlightClock Dₙ B B₁) (he : 0 < ε) :
    ∃ L > 1, ∀ i j K, Margins C B₁ i j L δ K → IsCompact K →
    ∀ᶠ n in atTop, ∀ z ∈ K, ∀ x ∈ Icc 0 (stripLength Dₙ j i n),
      AnalyticAt ℂ (Yₙ n) (z,entryTime C j n x z) ∧
      AnalyticAt ℂ (entryTime C j n x) z ∧ ‖onStrip Yₙ C j n x z-v‖ ≤ ε ∧
      onStrip Yₙ C j n x z ∈ E n z := by
  obtain ⟨L,hL,hb⟩ := h ε he
  refine ⟨L,hL,fun i j K hm hk => ?_⟩
  refine on_compact hk (P := fun p => ∀ x ∈ Icc 0 (stripLength Dₙ j i p.1),
      AnalyticAt ℂ (Yₙ p.1) (p.2,entryTime C j p.1 x p.2) ∧
      AnalyticAt ℂ (entryTime C j p.1 x) p.2 ∧ ‖onStrip Yₙ C j p.1 x p.2-v‖ ≤ ε ∧
      onStrip Yₙ C j p.1 x p.2 ∈ E p.1 p.2) ?_
  intro a ha
  have hx := hm.interior hf ha 0
  simp only [add_zero,sub_zero] at hx
  filter_upwards [hb a,hx,hc.out a,(hc.near a).hol] with p hp hu he' ht x hz
  obtain ⟨hy,hl,hq⟩ := hp _ (hu _ hz)
  refine ⟨hy,?_,hl.le,hq ?_⟩
  · have hh : AnalyticAt ℂ (loopFamily C p.1 x) p.2 :=
      (((ht (tick x)).fun_sub analyticAt_const).fun_add analyticAt_const)
    exact (hh.fun_add analyticAt_id).fun_add analyticAt_const
  change turn p.2 * target (1 * entryTime C j p.1 x p.2) ∈ E p.1 p.2
  rw [one_mul,entryTime_target]
  exact he' _

end LeanLibrary.EscapePaths
