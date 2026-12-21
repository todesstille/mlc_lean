module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhaseAnchor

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


def HoldsTilt (Wₙ : ℕ → ℂ × ℂ → ℂ) (V : Set ℂ) (ρ L : ℝ) :=
  ∀ z ∈ V, ∀ᶠ n in atTop, |(Wₙ n (0,z)).re| ≤ L + 4*ρ*|(Wₙ n (0,z)).im|

theorem HoldsTilt.extract (ht : HoldsTilt Wₙ V ρ L) (hp : 0 < ρ)
    (hf : ProjectedFlow Wₙ V U 0) (hw : w ∈ V) (hn : U w ≠ 0) :
    ∃ v φ, StrictMono (φ : ℕ → ℕ) ∧ Tendsto (fun n => Wₙ (φ n) (0,w)) atTop (𝓝 v) ∧
      target v = U w := by
  let x : ℕ → ℂ := fun n => Wₙ n (0,w)
  have he : Tendsto (fun n => target (x n)) atTop (𝓝 (U w)) :=
    (hf.projects w hw).comp (show Tendsto (fun n : ℕ => (n,(0:ℂ),w))
      atTop (atTop ×ˢ 𝓝 ((0:ℂ),w)) from tendsto_id.prodMk tendsto_const_nhds)
  have hi : Tendsto (fun n => (x n).im) atTop (𝓝 (Real.log ‖U w‖/(2*Real.pi))) := by
    refine ((he.norm.log (norm_ne_zero_iff.mpr hn)).div_const _).congr' ?_
    exact Eventually.of_forall fun n => by
      simp only [target_norm,Real.log_exp]
      exact mul_div_cancel_left₀ _ (by positivity)
  have hr : ∀ᶠ n in atTop, |(x n).re| ≤ L+4*ρ*(|Real.log ‖U w‖/(2*Real.pi)|+1) := by
    filter_upwards [ht w hw,hi.abs.eventually (ge_mem_nhds (lt_add_one _))] with n hh hb
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity)))
  simpa only [one_mul,add_zero,comp_def,x] using
    projected_sequence (s := 1) (Or.inl rfl) hr (y := fun _ => 0) (c := 0)
      tendsto_const_nhds (v := U w) (by simpa using he) hn

theorem HoldsTilt.select (ht : HoldsTilt Wₙ V ρ L) (hp : 0 < ρ)
    (hf : ∀ a, ProjectedFlow Wₙ V U a) (ho : IsOpen V) (hc : Convex ℝ V)
    (hu : AnalyticOnNhd ℂ U V) (hn : ∀ z ∈ V, U z ≠ 0) (hw : w ∈ V) :
    ∃ φ X, StrictMono (φ : ℕ → ℕ) ∧ FixedLog U X V ∧ Tilted X V ρ L ∧
      ∀ z ∈ V, ∀ a, Flow (a,z) (Wₙ ∘ φ) (X z) := by
  obtain ⟨v,φ,hφ,hv,he⟩ := ht.extract hp (hf 0) hw (hn _ hw)
  have hf' := fun a => (hf a).along hφ.tendsto_atTop
  obtain ⟨X,hX,hx⟩ := flow_log ho hc hu hn hw he hf'
    (ProjectedFlow.pin hf' hw (hn _ hw) he hv)
  refine ⟨φ,X,hφ,hX,?_,hx⟩
  intro z hz
  have hh : Tendsto (fun n => Wₙ (φ n) (0,z)) atTop (𝓝 (X z)) :=
    (hx z hz 0).lim.comp (show Tendsto (fun n : ℕ => (n,(0:ℂ),z))
      atTop (atTop ×ˢ 𝓝 ((0:ℂ),z)) from tendsto_id.prodMk tendsto_const_nhds)
  exact tilt_limit hh (hφ.tendsto_atTop.eventually (ht z hz))

end LeanLibrary.EscapePaths
