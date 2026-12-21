module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginValue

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

def originExtended (f : ℕ → Origin o) (G : ℕ → ℂ × ℂ → ℂ) :=
  fun n => (f n).fullMap (G n)

theorem OriginContinuation.glued (h : OriginContinuation f₄ G a v w z k Wₙ Zₙ)
    (hc : OriginLimit f₄ g S)
    (hf : ∀ᶠ p in nearby a, (f₄ p.1).Fits p.2 (frozen G p.1 ((f₄ p.1).angle p.2))) :
    Flow (a,v) (originExtended f₄ G) (turn a * target ((f₄ 0).direction*z)) ∧
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), p.2.2 ∈ (f₄ p.1).escapingSet p.2.1 ↔
      originExtended f₄ G p.1 p.2 ∈ (f₄ p.1).escapingSet p.2.1 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,v)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he := (Origin.reserve_top hc.large).comp
    (tendsto_fst (g := 𝓝 (a,v)))
  have below {X : ℕ × ℂ × ℂ → ℝ} {x : ℝ} (hx : Tendsto X (atTop ×ˢ 𝓝 (a,v)) (𝓝 x)) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), X p < (f₄ p.1).reserve := by
    filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one x)),
      he.eventually (eventually_ge_atTop (x+1))] with p hp hh using hp.trans_le hh
  have hb := below ((continuous_re.continuousAt.tendsto.comp h.start.lim).abs)
  have hz := below (continuous_re.continuousAt.tendsto.comp h.finish.lim)
  have hh : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v),
      turn p.2.1 * target ((f₄ 0).direction * Zₙ p.1 p.2) = originExtended f₄ G p.1 p.2 := by
    filter_upwards [h.exact_step,ht.eventually hf,hb,hz,he.eventually (eventually_gt_atTop (k:ℝ))]
      with p hp hx hu hm hk
    obtain ⟨hi,hj,hl,hr,_⟩ := hp
    rw [← hc.orientation p.1]
    exact congrArg (turn p.2.1 * ·) (Origin.early_value hx hi hj hu hm hk hl hr).symm
  refine ⟨(h.finish.project _).congr hh,?_⟩
  filter_upwards [hh,h.exact_step] with p hp hx
  rw [← hp,← hc.orientation p.1]
  exact hx.2.2.2.2

theorem OriginLimit.read_point (h : OriginLimit f₄ g S) (ho : OriginOffset f₄ c)
    (ht : OriginOutlet f₄ Y) (hi : OriginInlet f₄ (outValue U))
    (hu : MarkedStrip.Parametrization g₂ U)
    (hs : F 0 = 0) (hg : RootFamily 0 F D G)
    (hr : Reads F D G (fun n => (f₄ n).parentExternal))
    (a : ℂ) (hf : ∀ᶠ p in nearby a, (f₄ p.1).Fits p.2 (frozen G p.1 ((f₄ p.1).angle p.2)))
    (hv : recorded F D Y (outValue U) (-o.loss) (f₄ 0).direction c v p) :
    Flow (a,v) (originExtended f₄ G) (turn a * p) ∧
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), q.2.2 ∈ (f₄ q.1).escapingSet q.2.1 ↔
      originExtended f₄ G q.1 q.2 ∈ (f₄ q.1).escapingSet q.2.1 := by
  obtain ⟨w,hw,z,hz,k,hv,hk,rfl⟩ := hv
  obtain ⟨_,_,hc⟩ := h.finite ho ht hi hu hs hg hr a hw hz hv hk
  exact hc.glued h hf

structure OriginMotion (f : ℕ → Origin o) (G : ℕ → ℂ × ℂ → ℂ)
    (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (c : ℂ) : Prop where
  point : ∀ a v p, recorded F D Y U (-o.loss) (f 0).direction c v p →
    Flow (a,v) (originExtended f G) (turn a * p) ∧
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), q.2.2 ∈ (f q.1).escapingSet q.2.1 ↔
      originExtended f G q.1 q.2 ∈ (f q.1).escapingSet q.2.1

theorem OriginMotion.single (h : OriginMotion f₄ G F D Y U c)
    (hv : recorded F D Y U (-o.loss) (f₄ 0).direction c v p) :
    readMap F D Y U (-o.loss) (f₄ 0).direction c v = p := by
  have he := recorded.spec (show v ∈ readDomain F D Y U (-o.loss) (f₄ 0).direction c from ⟨_,hv⟩)
  simpa only [turn_jet.2.1,one_mul] using
    tendsto_nhds_unique (h.point 0 _ _ he).1.lim (h.point 0 _ _ hv).1.lim

theorem OriginMotion.maps (h : OriginMotion f₄ G F D Y U c) :
    let V := readDomain F D Y U (-o.loss) (f₄ 0).direction c
    let H := readMap F D Y U (-o.loss) (f₄ 0).direction c
    Family H V (originExtended f₄ G) ∧ Reads H V (originExtended f₄ G) (fun n => (f₄ n).escapingSet) := by
  exact ⟨⟨fun a _ hv => (h.point a _ _ (recorded.spec hv)).1.hol,
    fun a _ hv => (h.point a _ _ (recorded.spec hv)).1.lim⟩,
    fun a _ hv _ _ => (h.point a _ _ (recorded.spec hv)).2⟩

end LeanLibrary.EscapePaths
