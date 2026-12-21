module

public import LeanLibrary.ComplexDynamics.EscapePaths.TransitAnalytic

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

/-- Only use values in the disk where the compact transit is read.
No regularity of this auxiliary function at the cutoff is needed. -/
def cutoff (F : ℂ → ℂ) (P : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  if ‖z‖ ≤ 2/5 then P n z else F z

theorem cutoff_joint (h : Based F S)
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint P₀ z (F z)) (hz : z ∈ S) :
    Joint (cutoff F P₀) z (F z) := by
  have hh : Tendsto (fun u : ℕ × ℂ => F u.2) (along z) (𝓝 (F z)) :=
    (h.analytic z hz).continuousAt.tendsto.comp point_limit
  by_cases hv : ‖z‖ < 1/2
  · intro V hV
    apply Filter.mem_map.mpr
    filter_upwards [hh.eventually (eventually_mem_set.mpr hV),
      (hp _ (mem_ball_zero_iff.mpr hv)).eventually (eventually_mem_set.mpr hV)]
      with u hu hx
    change cutoff F P₀ u.1 u.2 ∈ V
    rw [cutoff]; split <;> assumption
  apply hh.congr'
  filter_upwards [(point_limit (x := z)).norm.eventually
    (lt_mem_nhds (show (2:ℝ)/5 < ‖z‖ by linarith))] with u hu
  exact (ite_eq_right (not_le.mpr hu)).symm

theorem germ_samples (h : Based F S) (hu : RegularOrbit.Reference F U)
    (ht : Tendsto M₀ atTop atTop)
    (hs : ∀ᶠ n in atTop, Framed (P₀ n) (a₀ n) (U₀ n) (M₀ n) H₀ j₀)
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes P₀ a₀) z (F z)) :
    PetalLimit.Samples F S U (cutoff F (changes P₀ a₀)) U₀ M₀ := by
  have small : ∀ᶠ n in atTop, ∀ w ∈ OrbitComparison.band (M₀ n), ‖U₀ n w‖ ≤ 2/5 := by
    filter_upwards [hs] with n hn w hw
    have hh := hn.data.2.small _ hw
    rw [norm_mul] at hh
    have hl := (FixedPointSplitting.window_bounds hn.data.1.window_mem).2.1
    linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (U₀ n w))]
  refine ⟨h,hu,ht,fun _ hz => cutoff_joint h hp hz,
    hs.mono fun _ hn => hn.data.2.analytic,hs.mono fun _ hn => hn.data.2.mark,?_,?_⟩
  · filter_upwards [hs,small] with n hn hb w hw hv
    rw [cutoff,ite_eq_left (hb w hw)]
    exact (hn.data.2.abel _ hw _ hv).mpr rfl
  filter_upwards [small] with n hn w hw
  exact (hn w hw).trans (by norm_num)

theorem germ_moving (h : Based F S) (hu : RegularOrbit.Reference F U)
    (hd : OutletSelectionLimit.Range a₀ M₀ C₀)
    (hs : ∀ᶠ n in atTop, Framed (P₀ n) (a₀ n) (U₀ n) (M₀ n) H₀ j₀)
    (hp : ∀ z ∈ ball (0:ℂ) (1/2), Joint (changes P₀ a₀) z (F z)) :
    OutgoingPassage.Moving P₀ U₀ a₀ M₀ F U C₀ H₀ j₀ := by
  have ht : Tendsto M₀ atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [hd.room,hd.grows.eventually (eventually_ge_atTop (b-C₀))] with i hi he
    linarith
  have hg := germ_samples h hu ht hs hp
  refine ⟨hd,hs,h.base,hu,fun _ hz => hp _ (OutgoingPassage.core_unit hz),?_⟩
  intro w hw
  exact (PetalLimit.interior_limit hg hw.1).eval (u := id) tendsto_id tendsto_const_nhds

end LeanLibrary.EscapePaths
