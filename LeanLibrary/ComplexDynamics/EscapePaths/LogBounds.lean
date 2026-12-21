module

public import LeanLibrary.ComplexDynamics.EscapePaths.FilledMotion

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

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


theorem projected_bound (hs : s = 1 ∨ s = -1)
    (hx : ∀ᶠ n in atTop, |(x n).re| ≤ R)
    (hc : Tendsto y atTop (𝓝 c))
    (hv : Tendsto (fun n => target (s*x n+y n)) atTop (𝓝 v)) (hn : v ≠ 0) :
    ∃ B, ∀ᶠ n in atTop, x n ∈ closedBall (0:ℂ) B := by
  have hh := (hv.norm.log (norm_ne_zero_iff.mpr hn)).div_const (2*Real.pi)
  have he : Tendsto (fun n => (s*x n).im) atTop (𝓝 (Real.log ‖v‖/(2*Real.pi)-c.im)) := by
    refine (hh.sub (continuous_im.continuousAt.tendsto.comp hc)).congr' ?_
    exact Eventually.of_forall fun n => by
      simp only [target_norm,Real.log_exp,comp_apply,add_im]
      rw [mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0),add_sub_cancel_right]
  let r := |Real.log ‖v‖/(2*Real.pi)-c.im|+1
  refine ⟨R+r,?_⟩
  filter_upwards [hx,he.abs.eventually (ge_mem_nhds (lt_add_one _))] with i hi hu
  rw [mem_closedBall_zero_iff]
  apply (norm_le_abs_re_add_abs_im _).trans
  exact add_le_add hi (show |(x i).im| ≤ r by
    rcases hs with rfl|rfl <;> simpa [r] using hu)

theorem projected_sequence (hs : s = 1 ∨ s = -1)
    (hx : ∀ᶠ n in atTop, |(x n).re| ≤ R)
    (hc : Tendsto y atTop (𝓝 c))
    (hv : Tendsto (fun n => target (s*x n+y n)) atTop (𝓝 v)) (hn : v ≠ 0) :
    ∃ w φ, StrictMono (φ : ℕ → ℕ) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ target (s*w+c) = v := by
  obtain ⟨B,hB⟩ := projected_bound hs hx hc hv hn
  obtain ⟨w,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq' hB.frequently
  refine ⟨w,φ,hφ,ht,tendsto_nhds_unique ?_ (hv.comp hφ.tendsto_atTop)⟩
  exact (target_analytic _).continuousAt.tendsto.comp ((ht.const_mul s).add (hc.comp hφ.tendsto_atTop))

end LeanLibrary.EscapePaths
