module

public import LeanLibrary.ComplexDynamics.EscapePaths.BandChoice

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}


theorem Flow.congr (h : Flow ξ Yₙ v)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ξ, Yₙ p.1 p.2 = Zₙ p.1 p.2) :
    Flow ξ Zₙ v := by
  obtain ⟨_,ha,_,hb,hu⟩ := eventually_prod_iff.mp he
  refine ⟨?_,h.lim.congr' he⟩
  filter_upwards [h.hol,tendsto_fst.eventually ha,tendsto_snd.eventually
    (eventually_eventually_nhds.mpr hb)] with p hp hn hj
  exact hp.congr (hj.mono fun _ hz => hu hn hz)

def extended (f : ℕ → Stage o d) (G : ℕ → ℂ × ℂ → ℂ) :=
  fun n => (f n).fullMap (G n)

theorem Continuation.glued (h : Continuation f₀ G a v w z k Wₙ Zₙ)
    (hc : StageLimit f₀ g S)
    (hf : ∀ᶠ p in nearby a, (f₀ p.1).Fits p.2 (frozen G p.1 ((f₀ p.1).angle p.2))) :
    Flow (a,v) (extended f₀ G) (turn a * target ((f₀ 0).direction*z)) ∧
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), p.2.2 ∈ (f₀ p.1).escapingSet p.2.1 ↔
      extended f₀ G p.1 p.2 ∈ (f₀ p.1).escapingSet p.2.1 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,v)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he := (Stage.reserve_top hc.large).comp
    (tendsto_fst (g := 𝓝 (a,v)))
  have below {X : ℕ × ℂ × ℂ → ℝ} {x : ℝ} (hx : Tendsto X (atTop ×ˢ 𝓝 (a,v)) (𝓝 x)) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), X p < (f₀ p.1).reserve := by
    filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one x)),
      he.eventually (eventually_ge_atTop (x+1))] with p hp hh using hp.trans_le hh
  have hb := below ((continuous_re.continuousAt.tendsto.comp h.start.lim).abs)
  have hz := below (continuous_re.continuousAt.tendsto.comp h.finish.lim)
  have hh : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v),
      turn p.2.1 * target ((f₀ 0).direction * Zₙ p.1 p.2) = extended f₀ G p.1 p.2 := by
    filter_upwards [h.exact_step,ht.eventually hf,hb,hz,he.eventually (eventually_gt_atTop (k:ℝ))]
      with p hp hx hu hm hk
    obtain ⟨hi,hj,hl,hr,_⟩ := hp
    rw [← hc.orientation p.1]
    exact congrArg (turn p.2.1 * ·) (Stage.early_value hx hi hj hu hm hk hl hr).symm
  refine ⟨(h.finish.project _).congr hh,?_⟩
  filter_upwards [hh,h.exact_step] with p hp hx
  rw [← hp,← hc.orientation p.1]
  exact hx.2.2.2.2

end LeanLibrary.EscapePaths
