module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseBridge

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

theorem base_escape_open_input (hz : runsAway Q₀ z) : z ∈ baseExterior 0 0 := by
  obtain ⟨C,hC⟩ := (ExteriorLogarithm.filled_compact (param 0)).isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := (hz.eventually (eventually_gt_atTop (4*C+2))).exists
  have he (n : ℕ) : z ∈ baseExterior 0 0 ↔ Q₀^[n] z ∈ baseExterior 0 0 := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [iterate_succ_apply',ih]
      simpa only [baseAction,turn_jet.2.1,one_mul] using base_test 0 0 (Q₀^[n] z)
  apply (he k).mpr
  change ExternalPotential.potential (param 0) (affine 0 (scaled 0 (Q₀^[k] z))) ≠ 0
  intro h
  have h₁ := hC _ (ExternalPotential.potential_zero.mp h)
  have heq (u : ℂ) : affine 0 (scaled 0 u) = (1/2:ℂ)-u/4 := by
    rw [affine,scale,scaled,turn_jet.2.1,criticalValue]
    ring
  rw [heq] at h₁
  have ht := norm_sub_norm_le ((Q₀^[k] z)/4) (1/2:ℂ)
  rw [norm_sub_rev,norm_div,norm_div] at ht
  norm_num at ht
  linarith

theorem FirstOutlet.read_runs (h : FirstOutlet f₅ Y)
    (hw : w ∈ outlet (-e.loss)) (hz : runsAway Q₀ (Y w)) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
      target ((f₅ 0).direction * p.2.2 + (f₅ p.1).offset p.2.1) ∈
        (f₅ p.1).escapingSet p.2.1 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he := ((h.parent a).comp ht).prodMk_nhds ((h.chart a).limit w hw)
  filter_upwards [he.eventually (base_external_open (base_escape_open_input hz)),h.read a w hw]
    with p hp hh using hh hp

theorem Flow.fix_point (h : Flow (a,w) Yₙ u) :
    Tendsto (fun p : ℕ × ℂ => Yₙ p.1 (p.2,w)) (nearby a) (𝓝 u) ∧
    ∀ᶠ p in nearby a, AnalyticAt ℂ (fun z => Yₙ p.1 (z,w)) p.2 := by
  have ht : Tendsto (fun p : ℕ × ℂ => (p.1,p.2,w)) (nearby a) (atTop ×ˢ 𝓝 (a,w)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  refine ⟨h.lim.comp ht,?_⟩
  filter_upwards [ht.eventually h.hol] with p hp
  exact hp.comp (f := fun z => (z,w)) (analyticAt_id.prod analyticAt_const)

def bend (f : J → ℂ) (B : ℕ → ℂ → ℂ) (n : ℕ) (t : J) (z : ℂ) :=
  f t + (1-timePoint t)*B n z

theorem near_bend (hf : Continuous f) (ht : Tendsto (uncurry B) (nearby a) (𝓝 0))
    (ha : ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2) : NearPath a f (bend f B) := by
  obtain ⟨ρ,hρ,hh⟩ := near_disk ha
  refine ⟨hf,ha.mono fun _ hp _ => analyticAt_const.fun_add (analyticAt_const.fun_mul hp),
    ⟨ρ,hρ,?_⟩,?_⟩
  · filter_upwards [hh] with n hn z hz
    exact ((hf.continuousAt.comp continuousAt_fst).add
      ((continuousAt_const.sub (timePoint_cont.continuousAt.comp continuousAt_fst)).mul
      ((hn _ hz.2).continuousAt.comp continuousAt_snd))).continuousWithinAt
  intro ε he
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ε by simpa))] with p hp t
  rw [bend,add_sub_cancel_left,norm_mul]
  have hv : ‖1-timePoint t‖ ≤ 1 := by
    rw [timePoint,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    linarith [t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hp.le

end LeanLibrary.EscapePaths
