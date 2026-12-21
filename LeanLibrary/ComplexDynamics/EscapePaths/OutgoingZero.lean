module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualStage

public import LeanLibrary.ComplexDynamics.OutgoingPassage.Result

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

theorem core_gap (hh : F ∈ baseClass) (hz : z ∈ OutgoingPassage.core) :
    3/4 * ‖z‖^2 ≤ ‖F z-z‖ := by
  have hx : z ∈ closedBall (0:ℂ) radius := closedBall_subset_closedBall
    (by norm_num [radius] : radius/4 ≤ radius) hz
  have hd := base_data hh
  have hs := (secant_bounds (slope_control hh) 0 (mem_closedBall_self
    (by norm_num [radius])) z hx).1
  rw [(slope_analytic hd).2,sub_zero] at hs
  have ha := sub_smul_dslope F 0 z
  rw [sub_zero,smul_eq_mul,hd.zero,sub_zero] at ha
  have he : F z - z = z * (slopeMap F z - 1) := by
    rw [mul_sub,mul_one,slopeMap,ha]
  rw [he,norm_mul]
  exact (show 3/4 * ‖z‖^2 = ‖z‖ * (3/4 * ‖z‖) by ring).trans_le
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

theorem outlet_left (C : ℝ) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, ball (x-(n:ℂ)) ((n:ℝ)/2) ⊆ outlet C := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2*(x.re-C)))] with n hn z hz
  have hh := (abs_re_le_norm _).trans_lt (by rwa [← dist_eq_norm] : ‖z - (x-n)‖ < (n:ℝ)/2)
  rw [sub_re,sub_re,natCast_re] at hh
  change z.re < C
  linarith [(abs_lt.mp hh).2]

theorem outlet_center (C : ℝ) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, x-(n:ℂ) ∈ outlet C ∧ x-(n:ℂ)+1 ∈ outlet C := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (x.re-C+1))] with n hn
  change (x-(n:ℂ)).re < C ∧ (x-(n:ℂ)+1).re < C
  simp only [add_re,one_re,sub_re,natCast_re]
  constructor <;> linarith

theorem outlet_zero (hh : F ∈ baseClass) (r : Repeller F g C₀)
    (ht : ∀ᶠ n : ℕ in atTop, g (w-n) ∈ OutgoingPassage.core) :
    Tendsto (fun n : ℕ => g (w-n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ht,outlet_center C₀ w,outlet_left C₀ w,r.toChart.disks w,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (max 256 (128/ε^2)))] with n hc hx hs₀ hd hn
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hn
  have hp : 0 < (n:ℝ) := by linarith
  have hτ : 4/(n:ℝ) ≤ 1/64 := by rw [div_le_iff₀ hp]; linarith
  have hm : w-(n:ℂ)+1 ∈ ball (w-n) (4/(n:ℝ) * ((n:ℝ)/2)) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_one]
    rw [show 4/(n:ℝ)*(n/2) = 2 by field_simp;ring]
    norm_num
  have hsub : MapsTo g (ball (w-n) ((n:ℝ)/2)) ({(0:ℂ)}ᶜ) := by
    intro z hz
    exact (r.omits z (hs₀ hz)).1
  have h := omitted hd hsub (show (0:ℂ) ∉ ({(0:ℂ)}ᶜ) by simp) hτ hm
  rw [← r.abel _ hx.1 hx.2,dist_eq_norm,dist_zero_right] at h
  have hs := (core_gap hh hc).trans h
  have hb := (r.omits _ hx.1).2
  rw [dist_zero_right]
  by_contra! hle
  have hl' : 128/(n:ℝ) < ε^2 := by
    rw [div_lt_iff₀ hp,mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hu
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16*(4/(n:ℝ))),
    show 16*(4/(n:ℝ))*(2/5) = (128/(n:ℝ))/5 by ring]

end LeanLibrary.EscapePaths
