module

public import LeanLibrary.ComplexDynamics.EscapePaths.Calibration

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

def perturbAngle (k : ℕ) (z : ℂ) := ((k:ℂ)-z)⁻¹

theorem perturb_ready (e : Calibration) (h : Bornology.IsBounded K) :
    ∀ᶠ k in atTop, ∀ z ∈ K,
      e.right (perturbAngle k z) ∧ (perturbAngle k z)⁻¹ = (k:ℂ)-z := by
  obtain ⟨B,hB⟩ := h.exists_norm_le
  have hh := Metric.tendstoUniformlyOn_iff.mp (tune_limit 0 h) _ e.pos
  filter_upwards [hh,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max (B+1) (2*B)))] with k hk hb z hz
  obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
  have hn := (tune_large (a := 0) hb₁ (hB z hz)).1
  refine ⟨⟨?_,inv_ne_zero hn,?_⟩,inv_inv _⟩
  · have := hk z hz
    simpa [tune,perturbAngle,mem_ball,dist_comm] using this
  rw [perturbAngle,inv_im,inv_re,abs_div,abs_neg,abs_of_nonneg (normSq_nonneg _),
    sub_im,sub_re,natCast_re,natCast_im,zero_sub,abs_neg]
  refine div_le_div_of_nonneg_right ?_ (normSq_nonneg _)
  linarith [abs_im_le_norm z,re_le_norm z,hB z hz]

theorem tune_turn (ha : turn a = 1) (k : ℕ) (z : ℂ) :
    turn (tune a k z) = turn (perturbAngle k z) := by
  unfold turn at *
  rw [tune,mul_add,Complex.exp_add,ha,one_mul]
  rfl

theorem Stage.iterate (f : ℕ → Stage o d) (n k : ℕ) (t : ℂ) :
    moved (fun i => (f i).localAction) k n t =
    turn t * ((twist ((f n).baseMap t) (turn t))^[k] criticalValue / criticalValue) := by
  induction k with
  | zero => simp [moved,div_self cv_nonzero]
  | succ k ih =>
    simp only [moved,ih,iterate_succ_apply']
    unfold Stage.localAction uncurry Stage.localMap twist
    congr 3
    have := cv_nonzero
    field_simp

theorem normalized_iterate {B : ℝ} (h : NormalizedTransit.Normalized F a B g)
    (hk : (k₀:ℝ)+1 ≤ B) :
    (twist F (turn a))^[k₀] criticalValue = g (k₀+1) := by
  induction k₀ with
  | zero => simpa using h.mark.symm
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    rw [iterate_succ_apply',ih (by linarith),Nat.cast_succ]
    exact (h.abel _ ⟨by simp [AttractingSector.target],by simp only [add_re,natCast_re,one_re];linarith⟩
      _ ⟨by simp [AttractingSector.target]; positivity,by simpa only [add_re,natCast_re,one_re] using hk⟩).mpr rfl

end LeanLibrary.EscapePaths
