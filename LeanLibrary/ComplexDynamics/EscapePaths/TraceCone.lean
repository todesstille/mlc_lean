module

public import LeanLibrary.ComplexDynamics.EscapePaths.SteepShift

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


/-- Control at large positive and negative imaginary times. The cone
width is fixed before specifying the tolerance. -/
def TraceCone (Yₙ : ℕ → ℂ × ℂ → ℂ) (ρ : ℝ) (v : ℂ)
    (P₁ : ℕ → ℂ × ℂ → Prop) (E : ℕ → ℂ → Set ℂ) :=
  ∀ ε > 0, ∃ H > 0, ∀ a, ∀ᶠ p in nearby a, ∀ z ∈ steep ρ H,
    AnalyticAt ℂ (Yₙ p.1) (p.2,z) ∧ ‖Yₙ p.1 (p.2,z)-v‖ < ε ∧
    (P₁ p.1 (p.2,z) → Yₙ p.1 (p.2,z) ∈ E p.1 p.2)

theorem TraceCone.project (ht : TraceCone Yₙ ρ v P₁ (fun n t => E n (B n t)))
    (h : TipMotion Z (ball v r) Zₙ E E₁ B) (hr : 0 < r) (hz : ContinuousAt Z v) :
    TraceCone (insertAt Zₙ Yₙ) ρ (Z v) P₁ E₁ := by
  intro ε he
  obtain ⟨δ,hd,hh⟩ := h.uniform hr hz he
  obtain ⟨L,hl,hb⟩ := ht δ hd
  refine ⟨L,hl,fun a => ?_⟩
  filter_upwards [hh a,hb a] with p hp ha z hw
  obtain ⟨han,hv,hr'⟩ := ha z hw
  obtain ⟨haa,hd',hr''⟩ := hp (Yₙ p.1 (p.2,z)) (by rwa [mem_ball,dist_eq_norm])
  exact ⟨haa.comp (f := fun q => (q.1,Yₙ p.1 q)) (analyticAt_fst.prod han),
    hd',hr'' ∘ hr'⟩

theorem TraceCone.bounded (ht : TraceCone Yₙ ρ v P₁ E) :
    ∃ H > 0, ∀ a, UniformPatch Yₙ (steep ρ H) a (1+‖v‖) := by
  obtain ⟨H,hH,hh⟩ := ht 1 one_pos
  refine ⟨H,hH,fun a => ?_⟩
  filter_upwards [hh a] with p hp z hz
  obtain ⟨ha,hb,_⟩ := hp z hz
  exact ⟨ha,by linarith [norm_sub_norm_le (Yₙ p.1 (p.2,z)) v]⟩

theorem TraceCone.propagate (ht : TraceCone Yₙ ρ v P₁ E) (hρ : 0 < ρ)
    (hs : η₀ = 1 ∨ η₀ = -1) (hg : Family F D G)
    (ha : AnalyticOnNhd ℂ X (side η₀ r)) (hi : MapsTo X (side η₀ r) D)
    (hl : ∀ z ∈ far R ∩ side η₀ r ∩ steep ρ H₀, ∀ a, InverseAt G Yₙ s a z (X z)) :
    ∃ H > max r 0, ∀ z ∈ steepSide η₀ ρ H, ∀ a, InverseAt G Yₙ s a z (X z) := by
  obtain ⟨H,hH,hh⟩ := ht.bounded
  obtain ⟨L,hL⟩ := exists_gt (max r (max H H₀))
  have hd₀ := (le_max_right _ _).trans_lt hL
  have he := (le_max_left _ _).trans_lt hd₀
  have hr := (le_max_left _ _).trans_lt hL
  have hv := (hH.trans he).le
  have hd : steepSide η₀ ρ L ⊆ side η₀ r :=
    fun _ hz => side_mono hr.le (steepSide_deep hv hs hz).2
  obtain ⟨w,hw⟩ := steepSide_far hs hρ R L
  refine ⟨L,max_lt hr (hH.trans he),fun z hz a => ?_⟩
  have hp : UniformPatch Yₙ (steepSide η₀ ρ L) a (1+‖v‖) :=
    (hh a).mono fun _ hb _ hx => hb _ (steep_mono le_rfl he.le (steepSide_deep hv hs hx).1)
  exact hp.propagate_inverse (steepSide_open _ _ _) (steepSide_convex _ _ _)
    ((steepSide_open _ _ _).inter (far_open _)) inter_subset_left hw
    (ha.mono hd) (hi.mono_left hd) hg (fun x hx => hl _ ⟨⟨hx.2,hd hx.1⟩,
      steep_mono le_rfl ((le_max_right _ _).trans hd₀.le) (steepSide_deep hv hs hx.1).1⟩ a) hz

end LeanLibrary.EscapePaths
