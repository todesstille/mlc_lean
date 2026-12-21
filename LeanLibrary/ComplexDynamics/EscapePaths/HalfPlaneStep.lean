module

public import LeanLibrary.ComplexDynamics.EscapePaths.LowerLoop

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


/-- Schwarz estimate for a logarithm. In a one-sided range the loss
is proportional to the imaginary height at the center, with no bound
on the degree of the exponential map. -/
theorem halfplane_ratio (hv : v.im < 0) (hw : w.im < 0) :
    w - conj v ≠ 0 ∧ ‖(w-v)/(w-conj v)‖ ≤ 1 := by
  have hn : w-conj v ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    rw [sub_im,conj_im,zero_im] at hh
    linarith
  refine ⟨hn,?_⟩
  rw [norm_div,div_le_one (norm_pos_iff.mpr hn)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [normSq_apply,sub_re,conj_re,sub_im,conj_im]
  nlinarith [mul_pos_of_neg_of_neg hv hw]

theorem halfplane_change (h : AnalyticOnNhd ℂ F (ball w R))
    (hf : ∀ z ∈ ball w R, (F z).im < 0) (hz : z ∈ ball w R)
    (ht : dist z w ≤ δ*R) (hd : δ ≤ 1/2) :
    ‖F z - F w‖ ≤ 4*δ*|(F w).im| := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hw := hf _ (mem_ball_self hr)
  let H := fun x => (F x - F w)/(F x - conj (F w))
  have ha : AnalyticOnNhd ℂ H (ball w R) := fun x hx =>
    ((h x hx).fun_sub analyticAt_const).div
      ((h x hx).fun_sub analyticAt_const) (halfplane_ratio hw (hf _ hx)).1
  have h₀ : H w = 0 := by simp [H]
  have hm : MapsTo H (ball w R) (closedBall (H w) 1) := by
    rw [h₀]; exact fun x hx => mem_closedBall_zero_iff.mpr (halfplane_ratio hw (hf _ hx)).2
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball ha.differentiableOn hm hz
  rw [h₀,dist_zero_right,one_div,inv_mul_eq_div] at hh
  have he := hh.trans ((div_le_iff₀ hr).mpr ht)
  have hp := norm_nonneg _ |>.trans he
  unfold H at he
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (halfplane_ratio hw (hf _ hz)).1)] at he
  have hs : ‖F w-conj (F w)‖ = 2*|(F w).im| := by
    rw [Complex.sub_conj]
    simp
  have hu := norm_sub_le_norm_sub_add_norm_sub (F z) (F w) (conj (F w))
  rw [hs] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu hp,norm_nonneg (F z-F w)]

end LeanLibrary.EscapePaths
