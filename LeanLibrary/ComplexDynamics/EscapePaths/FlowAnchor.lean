module

public import LeanLibrary.ComplexDynamics.EscapePaths.ProjectedFlow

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


theorem ProjectedFlow.follow (h : ProjectedFlow Wₙ V U a)
    (ho : IsOpen V) (hc : Convex ℝ V) (hu : AnalyticOnNhd ℂ U V)
    (hn : ∀ z ∈ V, U z ≠ 0) (hx : FixedLog U X V)
    (hw : w ∈ V) (hp : Tendsto (fun p : ℕ × ℂ => Wₙ p.1 (p.2,w)) (nearby a) (𝓝 (X w)))
    (hz : z ∈ V) : Flow (a,z) Wₙ (X z) := by
  obtain ⟨K,hK,hk,hd,hw',hz'⟩ := compact_bridge ho hc hw hz
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,z)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2)
      (atTop ×ˢ 𝓝 (a,z)) (𝓝 z) := continuousAt_snd.tendsto.comp tendsto_snd
  have hl := (((hx.regular _ hz).continuousAt.tendsto.comp he).sub_const (X w)).add (hp.comp ht)
  rw [sub_add_cancel] at hl
  refine ⟨h.regular _ hz,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := log_variation (half_pos hε)
  filter_upwards [ht.eventually (h.ratio hk hK hu hn hδ),he hz',
    hl.eventually (ball_mem_nhds _ (half_pos hε))] with p hb hv hl'
  have hu' := hh hd hb.1 (hx.regular.continuousOn.mono hK)
    (fun u hv => by rw [hx.projects _ (hK hv)];exact hb.2 u hv) _ hw' _ hv
  change ‖Wₙ p.1 p.2-Wₙ p.1 (p.2.1,w)-(X p.2.2-X w)‖ < ε/2 at hu'
  rw [sub_sub,add_comm (Wₙ _ _)] at hu'
  rw [← dist_eq_norm] at hu'
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add hu' (mem_ball.mp hl')).trans_eq (add_halves ε))

theorem flow_log (ho : IsOpen V) (hc : Convex ℝ V)
    (hu : AnalyticOnNhd ℂ U V) (hn : ∀ z ∈ V, U z ≠ 0)
    (hw : w ∈ V) (he : target v = U w)
    (hf : ∀ a, ProjectedFlow Wₙ V U a)
    (hp : ∀ a, Tendsto (fun p : ℕ × ℂ => Wₙ p.1 (p.2,w)) (nearby a) (𝓝 v)) :
    ∃ X, FixedLog U X V ∧ ∀ z ∈ V, ∀ a, Flow (a,z) Wₙ (X z) := by
  obtain ⟨Y,hY,hv,hy⟩ := lift_turn ho hc hu hn hw (show turn (-v) = U w from he)
  have hx : FixedLog U (fun z => -Y z) V :=
    ⟨fun z hz => (hY z hz).neg,fun z hz => by rw [target,neg_neg,hy z hz]⟩
  exact ⟨_,hx,fun z hz a => (hf a).follow ho hc hu hn hx hw (by simpa [hv] using hp a) hz⟩

end LeanLibrary.EscapePaths
