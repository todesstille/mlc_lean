module

public import LeanLibrary.ComplexDynamics.EscapePaths.Expanding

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

theorem scale_small (hz : ‖z‖ < 27/8) : criticalValue * z ∈ ball (0:ℂ) (1/2) := by
  rw [mem_ball_zero_iff,norm_mul,criticalValue,norm_div,norm_neg]
  norm_num
  linarith

theorem Stage.Room.local_analytic (h : u₀.Room) :
    AnalyticOnNhd ℂ (uncurry u₀.localMap) (ball 0 u₀.width ×ˢ ball 0 (27/8)) := by
  rintro ⟨t,z⟩ htz
  have hh : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,criticalValue*p.2)) (t,z) :=
    analyticAt_fst.prod (analyticAt_const.fun_mul analyticAt_snd)
  have he := (h.analytic (t,criticalValue*z) ⟨htz.1,scale_small (mem_ball_zero_iff.mp htz.2)⟩).comp
    (f := fun p : ℂ × ℂ => (p.1,criticalValue*p.2)) hh
  have ht : AnalyticAt ℂ (turn ∘ (Prod.fst : ℂ × ℂ → ℂ)) (t,z) :=
    (turn_jet.1 _ (mem_univ _)).comp analyticAt_fst
  exact ht.fun_mul he.div_const

/-- After removal of the marked multiplier, the phase variation on
the fixed dynamical disk costs one inverse final denominator. -/
theorem Stage.Room.variation (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width)
    (hz : z ∈ ball (0:ℂ) (1/2)) :
    dist (u₀.baseMap t z) (u₀.baseMap 0 z) ≤ 1296 / u₀.width * ‖t‖ := by
  let g (t) := u₀.baseMap t z
  have hd : AnalyticOnNhd ℂ g (ball 0 u₀.width) := by
    intro w hw
    have hg : AnalyticAt ℂ (fun p : ℂ => (p,z)) w := analyticAt_id.prod analyticAt_const
    exact (h.analytic (w,z) ⟨hw,hz⟩).comp (f := fun p => (p,z)) hg
  have hb (w) (hw : w ∈ ball (0:ℂ) u₀.width) : ‖g w‖ ≤ 648 :=
    (base_data (h.valid hw).based.base).bounded z hz
  have hm : MapsTo g (ball 0 u₀.width) (closedBall (g 0) 1296) := by
    intro w hw
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb w hw,hb 0 (mem_ball_self h.1)])
  simpa only [dist_zero_right,g] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm ht

theorem Stage.Room.normalized (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width)
    (hz : ‖z‖ < 27/8) :
    ‖u₀.localMap t z / turn t - u₀.localMap 0 z‖ ≤ 34992 * ‖t‖ / (|(u₀.digit:ℝ)|) := by
  have hv := h.variation ht (scale_small hz)
  have hn : turn t ≠ 0 := Complex.exp_ne_zero _
  rw [localMap,mul_div_cancel_left₀ _ hn,localMap,turn_jet.2.1,one_mul,← sub_div,norm_div,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  rw [dist_eq_norm,width] at hv
  exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 4/27)).trans_eq (by ring)

end LeanLibrary.EscapePaths
