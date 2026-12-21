module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalStage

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

def Stage.width (f : Stage o d) : ℝ := |(f.digit:ℝ)|/4

def Stage.Room (f : Stage o d) : Prop :=
  0 < f.width ∧ f.width + 1/targetR o.radius < |(f.digit:ℝ)| ∧
  2*(f.width + 2*lossR o.radius) < |(f.digit:ℝ)|

theorem Stage.growing (hf : Divergent (fun n => (f₀ n).toFrame)) :
    Tendsto (fun n => (f₀ n).width) atTop atTop := by
  simp only [Stage.width,Stage.absolute]
  exact (tendsto_natCast_atTop_atTop.comp (hf d le_rfl)).atTop_div_const (by norm_num)

theorem Stage.room (hf : Divergent (fun n => (f₀ n).toFrame)) :
    ∀ᶠ n in atTop, (f₀ n).Room := by
  have hw := Stage.growing hf
  filter_upwards [hw.eventually (eventually_gt_atTop 0),
    hw.eventually (eventually_gt_atTop (1/targetR o.radius)),
    hw.eventually (eventually_gt_atTop (2*lossR o.radius))] with n ha hb hc
  change 0 < (f₀ n).width at ha
  have hd : |((f₀ n).digit:ℝ)| = 4*(f₀ n).width := by rw [Stage.width];ring
  exact ⟨ha,by linarith,by linarith⟩

theorem Stage.Room.valid (h : u₀.Room) (ht : t ∈ ball (0:ℂ) u₀.width) : u₀.Valid t :=
  (u₀.input (mem_ball_zero_iff.mp ht).le h.2.1 h.2.2).1

theorem Stage.Room.angle (h : u₀.Room) : AnalyticOnNhd ℂ u₀.angle (ball 0 u₀.width) := by
  intro t ht
  have hn : (u₀.digit:ℂ)-t ≠ 0 := by
    intro he
    have hu := mem_ball_zero_iff.mp ht
    rw [← sub_eq_zero.mp he,norm_intCast] at hu
    unfold width at hu
    linarith [abs_nonneg (u₀.digit:ℝ)]
  exact (u₀.control.model.inverse.analytic _ (h.valid ht).last_mem).comp
    (f := u₀.last) ((analyticAt_const.fun_sub analyticAt_id).inv hn)

theorem Stage.Room.inputs (h : u₀.Room) :
    Inputs (u₀.family ∘ u₀.angle) (u₀.domain ∘ u₀.angle) u₀.angle
      (ball 0 u₀.width) o.scale := by
  have ha (t) (ht : t ∈ ball (0:ℂ) u₀.width) :=
    ball_subset_ball (half_le_self o.valid.radius.pos.le) (h.valid ht).small
  have e := u₀.control.model.disk
  refine ⟨isOpen_ball,fun t ht => e.based _ (ha _ ht),?_,h.angle,
    fun _ ht => ball_subset_ball o.valid.fits (h.valid ht).small,fun _ ht => (h.valid ht).sector⟩
  rintro ⟨t,z⟩ ht
  have hx₀ : AnalyticAt ℂ u₀.angle ((t,z).1) := h.angle t ht.1
  have hx : AnalyticAt ℂ (u₀.angle ∘ (Prod.fst : ℂ × ℂ → ℂ)) (t,z) :=
    hx₀.comp analyticAt_fst
  have hh : AnalyticAt ℂ (fun p : ℂ × ℂ => (u₀.angle p.1,p.2)) (t,z) :=
    hx.prod analyticAt_snd
  exact (e.joint (u₀.angle t,z) ⟨ha _ ht.1,ht.2⟩).comp (f := fun p : ℂ × ℂ => (u₀.angle p.1,p.2)) hh

theorem Stage.Room.analytic (h : u₀.Room) :
    AnalyticOnNhd ℂ (uncurry u₀.baseMap) (ball 0 u₀.width ×ˢ ball 0 (1/2)) := by
  have hr := SignedFamily.signed o.valid.pick.right h.inputs
    (fun _ ht => o.valid.window (h.valid ht).small) (show SheetVertex.Sign (-1) from Or.inr rfl)
  exact common_disk hr.normal hr.extends_on

end LeanLibrary.EscapePaths
