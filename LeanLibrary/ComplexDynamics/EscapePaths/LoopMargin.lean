module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopCuts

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


theorem LogMotion.clock_bound (h : LogMotion E b C) :
    ∃ M : ℝ, ∀ a, ∀ᶠ p in nearby a, ∀ x : ℝ,
      |(loopFamily C p.1 x p.2).re - x| ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn (h.near 0).cont.continuousOn
  refine ⟨M+2,fun a => ?_⟩
  filter_upwards [(h.near a).limit 1 one_pos] with p hp x
  have hh := norm_le_norm_sub_add (C p.1 (tick x) p.2) (b (tick x))
  have hz : ‖C p.1 (tick x) p.2‖ ≤ 1+M :=
    hh.trans (add_le_add (hp _) (hM _ (mem_univ _)))
  have hb := abs_le.mp ((abs_re_le_norm _).trans hz)
  simp only [loopFamily,loopClock,timePoint,add_re,sub_re,ofReal_re]
  exact abs_le.mpr ⟨by linarith [(tick x).property.2],by linarith [(tick x).property.1]⟩

def Margins (C : ℕ → J → ℂ → ℂ) (B₁ : ℕ → ℂ → ℂ) (i : ℕ) (j : ℤ)
    (L δ : ℝ) (K : Set ℂ) :=
  ∀ a ∈ K, ∀ᶠ p in nearby a, ∀ x : ℝ,
    L+x < (entryTime C j p.1 x p.2).re ∧
    (exitTime C B₁ i p.1 x p.2).re < -δ-L-x

/-- Choose the exit first, followed by one entry cutoff that is
independent of the sheet of the lifted parameter. -/
theorem LogMotion.margins (h : LogMotion E b C) (ht : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (L δ : ℝ) : ∀ᶠ i : ℕ in atTop, ∀ a : ℂ, ∀ r : ℝ, ∀ᶠ j : ℤ in atTop, ∀ m : ℤ,
      Margins C B₁ i (j-m) L δ (closedBall (a+m) r) := by
  obtain ⟨M,hM⟩ := h.clock_bound
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (δ+L+M-c.re+1))] with i hi a r
  filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (L+M-a.re+r+1))] with j hj m z hz
  have hh := (abs_le.mp (abs_re_le_norm (z-(a+m)))).1
  rw [mem_closedBall,dist_eq_norm] at hz
  rw [sub_re,add_re,intCast_re] at hh
  have he := (continuous_re.continuousAt.tendsto.comp (ht z)).eventually
    (lt_mem_nhds (show c.re-1 < c.re by linarith))
  have hv := (continuous_re.continuousAt.tendsto.comp (show Tendsto Prod.snd
      (nearby z) (𝓝 z) from tendsto_snd)).eventually
    (lt_mem_nhds (show z.re-1 < z.re by linarith))
  change δ+L+M-c.re+1 < (i:ℝ) at hi
  change L+M-a.re+r+1 < (j:ℝ) at hj
  filter_upwards [hM z,he,hv] with p hp hc hu x
  change c.re-1 < (B₁ p.1 p.2).re at hc
  change z.re-1 < p.2.re at hu
  simp only [entryTime,exitTime,add_re,sub_re,intCast_re,natCast_re,Int.cast_sub]
  exact ⟨by linarith [(abs_le.mp (hp x)).1],by linarith [(abs_le.mp (hp (-x))).2]⟩

end LeanLibrary.EscapePaths
