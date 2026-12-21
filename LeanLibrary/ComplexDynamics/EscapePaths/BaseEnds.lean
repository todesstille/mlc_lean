module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseCover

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


theorem base_entire : AnalyticOnNhd ℂ Q₀ univ :=
  fun _ _ => (analyticAt_id.fun_sub ((analyticAt_id.fun_pow 2).div_const (c := (4:ℂ)))).congr
    (Eventually.of_forall fun x => (base_formula x).symm)

theorem base_pullable : Pullable Q₀ D₀ := by
  intro g r y hg _ hy ht hn
  have hh : ∀ᶠ t in atHeight, g t ∈ closedBall (0:ℂ) (10 + ‖y‖) := by
    filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))] with t he
    change ‖Q₀ (g t)‖ < ‖y‖ + 1 at he
    rw [base_formula] at he
    have hu := norm_sub_norm_le ((g t)^2/4) (g t)
    rw [norm_sub_rev,norm_div,norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num] at hu
    apply mem_closedBall_zero_iff.mpr
    by_contra! h
    nlinarith [norm_nonneg y]
  obtain ⟨v,_,he,hv⟩ := analytic_trap hg (isCompact_closedBall _ _) hh
    (base_entire.mono (subset_univ _)) ht hn
  exact ⟨v,fun h => hy (he.symm.trans (by rw [show v = 4 from h,base_four])),he,hv⟩

theorem base_branches (hu : MarkedStrip.Parametrization Qzero U) :
    BranchEnds Q₀ D₀ (outValue U) := by
  intro A s r h
  have hr := h.nonneg.trans (show r ≤ r+1 by linarith)
  refine ⟨fun z => 4-outValue U z,r+1,4,by linarith,fun hh => hh rfl,
    fun z hz => analyticAt_const.fun_sub (inlet_analytic hu z (wing_inlet hr hz)),?_,?_,?_,?_⟩
  · intro t ht he
    change (4:ℂ) - outValue U t = 4 at he
    exact inlet_ne hu (wing_inlet hr ht) (by linear_combination -he)
  · intro t ht
    rw [← inlet_abel hu (wing_inlet hr ht),base_formula,base_formula]
    ring
  · simpa only [sub_zero] using (inlet_decay hu).zero.const_sub (4:ℂ)
  intro z hz
  have he := (h.value _ hz.1).trans (inlet_abel hu hz.1.1).symm
  exact ((base_equal he).resolve_left (h.other _ hz.1)).symm

end LeanLibrary.EscapePaths
