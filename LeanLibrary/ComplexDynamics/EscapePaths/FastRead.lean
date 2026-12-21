module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseTrace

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


def FastRead (G H Tₙ Uₙ : ℕ → ℂ × ℂ → ℂ) (B B₁ : ℕ → ℂ → ℂ) (s : ℂ) (L : ℝ) :=
  ∀ a : ℂ, ∀ w ∈ outlet L, ∀ z ∈ inlet, ∀ k : ℕ,
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w,z),
      (frozen G p.1 (B p.1 p.2.1))^[k] (Tₙ p.1 (p.2.1,p.2.2.1)) =
        Uₙ p.1 (p.2.1,p.2.2.2) →
      H p.1 (p.2.1,target (s*p.2.2.1+B₁ p.1 p.2.1)) =
        turn p.2.1 * target (s*p.2.2.2)

theorem StageLimit.fast_read (h : StageLimit f₀ g S) (hf : Fitting f₀ G) :
    FastRead G (extended f₀ G) (fun n => (f₀ n).repelling) (fun n => (f₀ n).attracting)
      (fun n => (f₀ n).angle) (fun n => (f₀ n).offset) (f₀ 0).direction (-o.loss) := by
  intro a w hw z hz k
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,w,z)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hp := (continuousAt_snd.tendsto.comp (show Tendsto Prod.snd
      ((atTop : Filter ℕ) ×ˢ 𝓝 (a,w,z)) (𝓝 (a,w,z)) from tendsto_snd))
  have hm := continuousAt_fst.tendsto.comp hp
  have hn := continuousAt_snd.tendsto.comp hp
  have he := (Stage.reserve_top h.large).comp
    (tendsto_fst (g := 𝓝 (a,w,z)))
  have below {X : ℕ × ℂ × ℂ × ℂ → ℝ} {x : ℝ} (hx : Tendsto X (atTop ×ˢ 𝓝 (a,w,z)) (𝓝 x)) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w,z), X p < (f₀ p.1).reserve := by
    filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one x)),
      he.eventually (eventually_ge_atTop (x+1))] with p hp hh using hp.trans_le hh
  have hw' := (tendsto_fst.prodMk ((tendsto_snd.comp ht).prodMk_nhds hm)).eventually
    (Stage.placed h.large a hw)
  have hz' := (tendsto_fst.prodMk ((tendsto_snd.comp ht).prodMk_nhds hn)).eventually
    (Stage.early_band h.large a (show 0 < z.re from hz))
  filter_upwards [ht.eventually (hf a),hw',hz',below (continuous_re.continuousAt.tendsto.comp hm).abs,
    below (continuous_re.continuousAt.tendsto.comp hn),he.eventually (eventually_gt_atTop (k:ℝ))]
    with p hf' hw' hz' hu hb hk hr
  rw [← h.orientation p.1]
  exact congrArg (turn p.2.1 * ·) (Stage.early_value hf' hw' hz' hu hb hk rfl hr)


theorem OriginLimit.fast_read (h : OriginLimit f₄ g S) (hf : OriginFitting f₄ G) :
    FastRead G (originExtended f₄ G) (fun n => (f₄ n).repelling) (fun n => (f₄ n).attracting)
      (fun n => (f₄ n).angle) (fun n => (f₄ n).offset) (f₄ 0).direction (-o.loss) := by
  intro a w hw z hz k
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,w,z)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hp := (continuousAt_snd.tendsto.comp (show Tendsto Prod.snd
      ((atTop : Filter ℕ) ×ˢ 𝓝 (a,w,z)) (𝓝 (a,w,z)) from tendsto_snd))
  have hm := continuousAt_fst.tendsto.comp hp
  have hn := continuousAt_snd.tendsto.comp hp
  have he := (Origin.reserve_top h.large).comp
    (tendsto_fst (g := 𝓝 (a,w,z)))
  have below {X : ℕ × ℂ × ℂ × ℂ → ℝ} {x : ℝ} (hx : Tendsto X (atTop ×ˢ 𝓝 (a,w,z)) (𝓝 x)) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w,z), X p < (f₄ p.1).reserve := by
    filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one x)),
      he.eventually (eventually_ge_atTop (x+1))] with p hp hh using hp.trans_le hh
  have hw' := (tendsto_fst.prodMk ((tendsto_snd.comp ht).prodMk_nhds hm)).eventually
    (Origin.placed h.large a hw)
  have hz' := (tendsto_fst.prodMk ((tendsto_snd.comp ht).prodMk_nhds hn)).eventually
    (Origin.early_band h.large a (show 0 < z.re from hz))
  filter_upwards [ht.eventually (hf a),hw',hz',below (continuous_re.continuousAt.tendsto.comp hm).abs,
    below (continuous_re.continuousAt.tendsto.comp hn),he.eventually (eventually_gt_atTop (k:ℝ))]
    with p hf' hw' hz' hu hb hk hr
  rw [← h.orientation p.1]
  exact congrArg (turn p.2.1 * ·) (Origin.early_value hf' hw' hz' hu hb hk rfl hr)

end LeanLibrary.EscapePaths
