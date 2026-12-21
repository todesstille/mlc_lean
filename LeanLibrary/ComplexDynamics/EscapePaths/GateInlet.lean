module

public import LeanLibrary.ComplexDynamics.EscapePaths.FlowAnchor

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


theorem Gate.inlet_flow (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (htop : ∀ a, Tendsto (uncurry Rₙ) (nearby a) atTop)
    (hi : ∀ a, RootFamily a U inlet Uₙ) (a : ℂ) :
    ProjectedFlow Wₙ inlet U a := by
  have hh (z) (hz : z ∈ inlet) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), AnalyticAt ℂ (Wₙ p.1) p.2 ∧
        target (Wₙ p.1 p.2) = Uₙ p.1 p.2 / turn (B p.1 p.2.1) := by
    have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
        (atTop ×ˢ 𝓝 (a,z)) (nearby a) :=
      tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
    have he : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2.re)
        (atTop ×ˢ 𝓝 (a,z)) (𝓝 z.re) :=
      continuous_re.continuousAt.tendsto.comp (continuousAt_snd.tendsto.comp tendsto_snd)
    filter_upwards [ht.eventually (h.window a),he.eventually (lt_mem_nhds (show 0 < z.re from hz)),
      he.eventually (gt_mem_nhds (lt_add_one _)),ht.eventually
        ((htop a).eventually (eventually_gt_atTop (z.re+1)))] with p hp hl hr hd
    have hx : p.2.2 ∈ insideBand (Rₙ p.1 p.2.1) 0 :=
      ⟨hl,by rw [sub_zero]; exact hr.trans hd⟩
    exact ⟨hp.panel _ hx,(eq_div_iff (show turn (B p.1 p.2.1) ≠ 0 from Complex.exp_ne_zero _)).mpr
      ((mul_comm ..).trans (hp.target_eq _ hx))⟩
  refine ⟨fun z hz => (hh _ hz).mono fun _ hp => hp.1,fun z hz => ?_⟩
  have ht := (Flow.cast (h.phase a) (h.hol a) z).lim
  have hb := ((hi a).limit _ hz).div ((turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp ht)
    (show turn 0 ≠ 0 from Complex.exp_ne_zero _)
  rw [turn_jet.2.1,div_one] at hb
  exact hb.congr' ((hh _ hz).mono fun _ hp => hp.2.symm)

theorem Gate.incoming (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hb : PassageBand U Uₙ G B Rₙ) (hu : AnalyticOnNhd ℂ U inlet)
    (hn : ∀ z ∈ inlet, U z ≠ 0) (he : target v = U 1) :
    ∃ X, FixedLog U X inlet ∧ ∀ z ∈ inlet, ∀ a, Flow (a,z) Wₙ (X z) :=
  flow_log inlet_open (far_convex 0) hu hn (show (1:ℂ) ∈ inlet by change 0 < (1:ℂ).re; simp)
    he (h.inlet_flow hb.large hb.input) h.anchor

end LeanLibrary.EscapePaths
