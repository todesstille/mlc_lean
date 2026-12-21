module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateExit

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


theorem visit_atFlight (B B₂ : ℕ → ℂ → ℂ) (Wₙ Yₙ : ℕ → ℂ × ℂ → ℂ)
    (η₀ : ℂ) (j : ℤ) :
    atFlight (visitGate B Wₙ Yₙ η₀ j) B₂ = visitGate B (atFlight Wₙ B₂) Yₙ η₀ j := by
  funext n p
  simp only [atFlight,visitGate,comp_apply,gateQuery,tickNext,add_right_comm p.2 (B₂ n p.1) 1]

theorem Gate.exit_inverse (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀) (hs : η₀ = 1 ∨ η₀ = -1) (j : ℤ)
    (hz : z+1 ∈ outlet K₀) (hw : Flow (a,z+1) (atFlight Wₙ B₂) u)
    (hi : InverseAt G Yₙ η₀ 0 (η₀*u+j) w) :
    SecondAt G Tₙ (atFlight (visitGate B Wₙ Yₙ η₀ j) B₂) B a z w := by
  rw [visit_atFlight]
  have hb := Flow.cast (h.phase a) (h.hol a) z
  have hn : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,tickNext p.2))
      (atTop ×ˢ 𝓝 (a,z)) (atTop ×ˢ 𝓝 (a,z+1)) :=
    tendsto_fst.prodMk ((tickNext_analytic _).continuousAt.tendsto.comp tendsto_snd)
  have hf : Flow (a,z) (fun n p => η₀*atFlight Wₙ B₂ n (tickNext p)+j) (η₀*u+j) := by
    refine ⟨?_,((hw.lim.comp hn).const_mul η₀).add_const _⟩
    filter_upwards [hn.eventually hw.hol] with p hp
    exact (analyticAt_const.fun_mul
      (hp.comp (f := tickNext) (tickNext_analytic _))).fun_add analyticAt_const
  refine ⟨hb.apply hf hi.1,?_⟩
  filter_upwards [(hb.pair hf).eventually hi.2,hn.eventually (h.exit_eq ht hz a)] with p hp hh
  exact hp.trans (by rw [shifted_target hs];exact hh.2.1)

theorem TraceCone.near (h : TraceCone Yₙ ρ w P₁ E) (he : 0 < ε) :
    ∃ H > 0, ∀ z ∈ steep ρ H, ∀ u, Flow (0,z) Yₙ u → u ∈ ball w ε := by
  obtain ⟨M,hM,ht⟩ := h _ (half_pos he)
  refine ⟨M,hM,fun z hz u hf => ?_⟩
  have hh : Tendsto (fun p : ℕ × ℂ => (p.1,p.2,z)) (nearby 0) (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  rw [mem_ball,dist_eq_norm]
  exact lt_of_le_of_lt (le_of_tendsto (((hf.lim.comp hh).sub_const w).norm)
    ((ht 0).mono fun _ hp => (hp z hz).2.1.le)) (half_lt_self he)

end LeanLibrary.EscapePaths
