module

public import LeanLibrary.ComplexDynamics.EscapePaths.IncomingArc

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

theorem input_cont (h : RegularOrbit.Reference g U) : Continuous (inputArc U) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases eq_or_ne t 0 with rfl|ht
  · rw [ContinuousAt,input_start]
    have hv : Tendsto (fun u : J => 18*u.val) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun u : J => 18*u.val) by fun_prop).continuousAt
        (x := 0) |>.tendsto
    exact squeeze_zero_norm (input_linear h) hv
  have hh : ContinuousAt inputTime t := by
    have hu : 0 < t.val := unitInterval.pos_iff_ne_zero.mpr ht
    exact continuous_ofReal.continuousAt.comp (continuous_subtype_val.continuousAt.inv₀ hu.ne')
  have hp := (h.analytic _ (input_mem (unitInterval.pos_iff_ne_zero.mpr ht))).continuousAt.comp hh
  exact (hp.div_const criticalValue).congr
    ((isOpen_ne.eventually_mem ht).mono fun _ hv => (ite_eq_right hv).symm)

theorem input_small (h : RegularOrbit.Reference g U) (t : J) :
    inputArc U t ∈ ball (0:ℂ) (27/8) := by
  by_cases ht : t = 0
  · rw [ht,input_start]; exact mem_ball_self (by norm_num)
  have hu := unitInterval.pos_iff_ne_zero.mpr ht
  rw [mem_ball_zero_iff,input_val hu,norm_div,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith [(h.small _ (input_mem hu)).2]

theorem arc_on_disk (hd : ball (0:ℂ) (27/8) ⊆ D)
    (hf : EqOn F (normalizeValue g) (ball 0 (27/8))) (hz : F 0 = 0)
    (h : RegularOrbit.Reference g U) : InvariantArc F D (inputArc U) slow := by
  refine ⟨input_cont h,input_start,?_,fun _ ht => input_ne h ht,
    fun t => hd (input_small h t),?_,?_,slow_step⟩
  · rw [input_val (by simp : (0:J) < 1),show inputTime 1 = 1 by simp [inputTime],
      h.marked,div_self cv_nonzero]
  · have hh : Continuous (fun t : J => t.val / (1+t.val)) := by
      apply Continuous.div continuous_subtype_val (by fun_prop)
      intro t
      have := t.property.1
      positivity
    exact hh.subtype_mk _
  intro t
  by_cases ht : t = 0
  · rw [ht,show slow 0 = 0 by ext; simp [slow],input_start,hz]
  have hu := unitInterval.pos_iff_ne_zero.mpr ht
  rw [hf (input_small h t),input_val hu,input_val (slow_step t hu).1,
    input_step hu,normalizeValue,mul_div_cancel₀ _ cv_nonzero,h.add _ (input_mem hu)]

theorem actual_arc (s : Sheet F D) (d : DisksAt F D 1) (hb : Based g S)
    (he : F =ᶠ[𝓝 0] normalizeValue g) (h : RegularOrbit.Reference g U) :
    InvariantArc F D (inputArc U) slow := by
  obtain ⟨hd,hf⟩ := s.contains_disk d hb he
  exact arc_on_disk hd hf s.fixed h

theorem StageLimit.arc (h : StageLimit f₀ g S) (s : Sheet F D)
    (d : DisksAt F D 1) (b : Family F D G) (he : Matches f₀ G) :
    ∃ q, InvariantArc F D q slow ∧ Injective q := by
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists h.based.base
  exact ⟨_,actual_arc s d h.based (h.matching s b he) hu,input_injective hu⟩

end LeanLibrary.EscapePaths
