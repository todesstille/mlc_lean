module

public import LeanLibrary.ComplexDynamics.EscapePaths.MovingLink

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

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}


/-- The extra iterate in SecondAt matches the first iterate of the old history.
It is taken only on a fixed outgoing window. -/
theorem PreimageClock.through (h : PreimageClock G Tₙ B W z (l+1) B₂)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hz : z ∈ outlet L) (hz' : z+1 ∈ outlet L)
    (hm : MovingSection G Tₙ E B k Z V Zₙ)
    (hp : ∀ a, SecondAt G Tₙ Vₙ B a z v) (hv : v ∈ V) :
    PreimageClock G Tₙ B W (Z v) (l+(k+1)) (alongClock (insertAt Zₙ Vₙ) B₂) := by
  have ht (a : ℂ) : Tendsto (fun p : ℕ × ℂ => (p.1,p.2,B₂ p.1 p.2))
      (nearby a) (atTop ×ˢ 𝓝 (a,z)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (h.lim a))
  have hh (a : ℂ) := (phase_flow a z).pair (hp a).1
  refine ⟨fun a => (hm.chart a _ hv).lim.comp ((hh a).comp (ht a)),?_⟩
  intro a
  filter_upwards [h.hit a,(ht a).eventually (ho.abel a _ hz hz'),
    (ht a).eventually (hp a).2,((hh a).comp (ht a)).eventually (hm.steps a _ hv)]
    with p hu h₁ h₂ h₃
  have he : (frozen G p.1 (B p.1 p.2))^[k] (Tₙ p.1 (p.2,alongClock (insertAt Zₙ Vₙ) B₂ p.1 p.2)) =
      Vₙ p.1 (p.2,B₂ p.1 p.2) := h₃.1
  have he' : frozen G p.1 (B p.1 p.2) (Vₙ p.1 (p.2,B₂ p.1 p.2)) =
      frozen G p.1 (B p.1 p.2) (Tₙ p.1 (p.2,B₂ p.1 p.2)) := h₂.trans h₁
  rw [iterate_add_apply,iterate_succ_apply',he,he',← iterate_succ_apply]
  exact hu

theorem TipSection.join_second (h : TipSection F D Y L Z w δ k)
    (hc : PassageCharts F D Y U L A₀) (hd : LinkData F D G E b W q σ)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D Y (outlet L) K s c)
    (hm : MovingSection G Tₙ E B k Z (ball w ε) Zₙ) (he : ε ≤ δ)
    (hz : z ∈ outlet L) (hz' : z+1 ∈ outlet L)
    (hh : History F D (Y z) (target (b 0)) (l+1))
    (hr : PreimageClock G Tₙ B W z (l+1) B₂)
    (hv : v ∈ D) (hf : F v = Y (z+1)) (hw : v ∈ ball w ε)
    (hp : ∀ a, SecondAt G Tₙ Vₙ B a z v) :
    MovingLink K E₁ (target (s*z+c))
      (alongClock (insertAt (projectedSection Zₙ s B₁) Vₙ) B₂) (projectedClock s B₁ B₂) := by
  have hv' := ball_subset_ball he hw
  have heq : F v = F (Y z) := hf.trans (hc.start _ hz hz').symm
  exact hc.moving_link hd ho hj (h.inside hv') hz
    (((h.history _ hv').snoc hv heq).append hh.drop) hh
    (hr.through ho hz hz' hm hp hw) hr

theorem TipSection.outside (h : TipSection F D Y L Z w δ k)
    (hj : Rejects F D Y (outlet L) K s c)
    (hv : v ∈ D) (hw : v ∈ ball w δ) (hf : F v ∈ transient F D) :
    tipProjection Z s c v ∉ K :=
  hj _ (h.inside hw) ((h.history _ hw).exterior (transient_back F D)
    ((transient_back F D).back _ hv hf))

end LeanLibrary.EscapePaths
