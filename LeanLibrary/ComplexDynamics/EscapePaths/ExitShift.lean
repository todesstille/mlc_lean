module

public import LeanLibrary.ComplexDynamics.EscapePaths.LiftSelection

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


structure ExitShift (Uₙ Tₙ : ℕ → ℂ × ℂ → ℂ) (B₂ : ℕ → ℂ → ℂ)
    (Rₙ : ℕ → ℂ → ℝ) (K₀ : ℝ) : Prop where
  long : ∀ a : ℂ, Tendsto (fun p : ℕ × ℂ => (B₂ p.1 p.2).re) (nearby a) atTop
  hol : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B₂ p.1) p.2
  end_eq : atFlight Uₙ B₂ = Tₙ
  span : ∀ n t, Rₙ n t = (B₂ n t).re+K₀

theorem Stage.exit_shift (hf : Divergent (fun n => (f₀ n).toFrame)) :
    ExitShift (fun n => (f₀ n).attracting) (fun n => (f₀ n).repelling)
      (fun n => (f₀ n).flight) (fun n => (f₀ n).span) (-o.loss) := by
  refine ⟨Stage.long_flight hf,fun a => (Stage.eventually_room hf a).mono fun _ hv =>
    hv.1.flight _ hv.2,?_,fun n t => rfl⟩
  funext n p
  simp only [atFlight,attracting,repelling,endTime,add_right_comm p.2 ((f₀ n).flight p.1) 1]

theorem ExitShift.window (h : ExitShift Uₙ Tₙ B₂ Rₙ K₀)
    (hw : w ∈ outlet K₀) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
      p.2.2+B₂ p.1 p.2.1 ∈ insideBand (Rₙ p.1 p.2.1) 0 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2.re)
      (atTop ×ˢ 𝓝 (a,w)) (𝓝 w.re) :=
    continuous_re.continuousAt.tendsto.comp (continuousAt_snd.tendsto.comp tendsto_snd)
  filter_upwards [he.eventually (gt_mem_nhds (show w.re < K₀ from hw)),
    he.eventually (lt_mem_nhds (sub_one_lt _)),
    ht.eventually ((h.long a).eventually (eventually_gt_atTop (1-w.re)))] with p hu hl hr
  change p.2.2.re < K₀ at hu
  change w.re-1 < p.2.2.re at hl
  change 1-w.re < (B₂ p.1 p.2.1).re at hr
  rw [h.span]
  constructor <;> rw [add_re] <;> linarith

end LeanLibrary.EscapePaths
