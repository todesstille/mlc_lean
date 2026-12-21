module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletSlit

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

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}

variable {Z : ℂ → ℂ}

variable {η₀ : ℂ} {m₁ : ℤ}


def inletLog (A z : ℂ) := (Complex.log (-reverseTime A z) - Complex.log (-A⁻¹))/kappa

theorem inletLog_right (ha : A₀ ≠ 0) (hz : z ≠ 0) :
    target (inletLog A₀ z) = z := by
  rw [target,inletLog,turn,mul_neg,mul_div_cancel₀ _ kappa_size.2.2,neg_sub,Complex.exp_sub,
    Complex.exp_log (by exact neg_ne_zero.mpr (inv_ne_zero ha)),
    Complex.exp_log (by exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero ha hz))),reverseTime]
  field_simp

theorem inletLog_real (A₀ z : ℂ) : |(inletLog A₀ z).re| ≤ 1 := by
  have hx (x : ℂ) : x/kappa = x/I/((2*Real.pi:ℝ):ℂ) := by
    rw [kappa,ofReal_mul,ofReal_ofNat]
    ring
  rw [inletLog,hx,Complex.div_I,div_ofReal_re,neg_re,Complex.mul_I_re,neg_neg,
    sub_im,log_im,log_im,abs_div,abs_of_pos (by positivity : 0 < 2 * Real.pi),div_le_iff₀ (by positivity),one_mul]
  exact (abs_sub _ _).trans ((add_le_add (abs_arg_le_pi _) (abs_arg_le_pi _)).trans_eq
    (two_mul _).symm)

theorem inletLog_analytic (ha : A₀ ≠ 0) (hz : z ≠ 0) (hh : -reverseTime A₀ z ∈ slitPlane) :
    AnalyticAt ℂ (inletLog A₀) z := by
  have hb : AnalyticAt ℂ (fun u => -reverseTime A₀ u) z :=
    ((analyticAt_const.fun_mul analyticAt_id).inv (mul_ne_zero ha hz)).neg
  exact ((hb.clog hh).fun_sub analyticAt_const).div_const

theorem PassageCharts.clock (h : PassageCharts F D Y U L A₀) (hU : InletDecay U) (R : ℝ) :
    ∀ᶠ z in infinityInlet, AnalyticAt ℂ (inletLog A₀ ∘ U) z ∧
      (inletLog A₀ (U z)).im < -R := by
  filter_upwards [at_inlet,h.slit hU,hU.zero.norm.eventually
    (gt_mem_nhds (by rw [norm_zero]; exact Real.exp_pos (2*Real.pi*(-R))))] with z hz ht he
  refine ⟨(inletLog_analytic h.drift.1 (h.omits _ hz) ht).comp (h.incoming _ hz),?_⟩
  change ‖U z‖ < _ at he
  have hh := target_norm (inletLog A₀ (U z))
  rw [inletLog_right h.drift.1 (h.omits _ hz)] at hh
  rw [hh,Real.exp_lt_exp] at he
  exact lt_of_mul_lt_mul_left he (by positivity)

end LeanLibrary.EscapePaths
