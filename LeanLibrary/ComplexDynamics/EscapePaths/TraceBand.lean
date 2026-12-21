module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualBand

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


/-- Control in the two-sided interior. The test P can encode escape
of the original input, independently of any choice of logarithm. -/
def TraceBand (Yₙ : ℕ → ℂ × ℂ → ℂ) (Rₙ : ℕ → ℂ → ℝ) (v : ℂ)
    (P₁ : ℕ → ℂ × ℂ → Prop) (E : ℕ → ℂ → Set ℂ) :=
  ∀ ε > 0, ∃ L > 1, ∀ a, ∀ᶠ p in nearby a, ∀ z ∈ insideBand (Rₙ p.1 p.2) L,
    AnalyticAt ℂ (Yₙ p.1) (p.2,z) ∧ ‖Yₙ p.1 (p.2,z) - v‖ < ε ∧
    (P₁ p.1 (p.2,z) → Yₙ p.1 (p.2,z) ∈ E p.1 p.2)

def insertAt (Zₙ Yₙ : ℕ → ℂ × ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  Zₙ n (p.1,Yₙ n p)

theorem TipMotion.uniform (h : TipMotion Z (ball v r) Zₙ E E₁ B)
    (hr : 0 < r) (hz : ContinuousAt Z v) (he : 0 < ε) :
    ∃ δ > 0, ∀ a, ∀ᶠ p in nearby a, ∀ z ∈ ball v δ,
      AnalyticAt ℂ (Zₙ p.1) (p.2,z) ∧ ‖Zₙ p.1 (p.2,z) - Z v‖ < ε ∧
      (z ∈ E p.1 (B p.1 p.2) → Zₙ p.1 (p.2,z) ∈ E₁ p.1 p.2) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds v hr) (hz.preimage_mem_nhds (ball_mem_nhds _ he)))
  refine ⟨δ,hd,fun a => ?_⟩
  suffices hh : ∀ᶠ p in nearby a, ∀ z ∈ closedBall v δ,
      AnalyticAt ℂ (Zₙ p.1) (p.2,z) ∧ ‖Zₙ p.1 (p.2,z) - Z v‖ < ε ∧
      (z ∈ E p.1 (B p.1 p.2) → Zₙ p.1 (p.2,z) ∈ E₁ p.1 p.2) from
    hh.mono fun _ hp _ hx => hp _ (ball_subset_closedBall hx)
  refine near_compact (a := a) (isCompact_closedBall v δ) (P := fun p =>
    AnalyticAt ℂ (Zₙ p.1) p.2 ∧ ‖Zₙ p.1 p.2 - Z v‖ < ε ∧
      (p.2.2 ∈ E p.1 (B p.1 p.2.1) → Zₙ p.1 p.2 ∈ E₁ p.1 p.2.1)) ?_
  intro z hw
  obtain ⟨hh,hz'⟩ := hδ hw
  have hc := h.chart a z hh
  filter_upwards [hc.hol,hc.lim.eventually (isOpen_ball.mem_nhds
    (show Z z ∈ ball (Z v) ε from hz')),h.read a z hh] with p ha hp hb
  exact ⟨ha,by rw [dist_eq_norm] at hp; exact hp,hb⟩

theorem TraceBand.project (ht : TraceBand Yₙ Rₙ v P₁ (fun n t => E n (B n t)))
    (h : TipMotion Z (ball v r) Zₙ E E₁ B) (hr : 0 < r) (hz : ContinuousAt Z v) :
    TraceBand (insertAt Zₙ Yₙ) Rₙ (Z v) P₁ E₁ := by
  intro ε he
  obtain ⟨δ,hd,hh⟩ := h.uniform hr hz he
  obtain ⟨L,hl,hb⟩ := ht δ hd
  refine ⟨L,hl,fun a => ?_⟩
  filter_upwards [hh a,hb a] with p hp ha z hw
  obtain ⟨han,hv,hr'⟩ := ha z hw
  obtain ⟨haa,hd',hr''⟩ := hp (Yₙ p.1 (p.2,z)) (by rwa [mem_ball,dist_eq_norm])
  exact ⟨haa.comp (f := fun q => (q.1,Yₙ p.1 q)) (analyticAt_fst.prod han),
    hd',hr'' ∘ hr'⟩

end LeanLibrary.EscapePaths
