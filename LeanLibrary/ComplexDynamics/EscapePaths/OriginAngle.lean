module

public import LeanLibrary.ComplexDynamics.EscapePaths.Origin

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


structure Origin.Valid (f : Origin o) (t : ℂ) : Prop where
  small : f.angle t ∈ ball (0:ℂ) (o.radius/2)
  sector : LiftSeam.sector (f.angle t)

theorem Origin.recip (f : Origin o) (t : ℂ) : (f.angle t)⁻¹ = (f.digit:ℂ)-t := inv_inv _

theorem Origin.Valid.turn_eq (_h : u₁.Valid t) :
    turn (-LocatedReturn.angle Qzero (u₁.angle t) 1) = turn t := by
  rw [LocatedReturn.angle,ite_eq_left rfl,u₁.recip,neg_sub,sub_eq_add_neg,← Int.cast_neg,
    turn_add_int]

theorem Origin.Room.valid (h : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width) : u₁.Valid t := by
  have hn := norm_sub_norm_le (u₁.digit:ℂ) t
  rw [norm_intCast] at hn
  have hp := half_pos o.valid.radius.pos
  have hx := mem_ball_zero_iff.mp ht
  have he : |(u₁.digit:ℝ)| = 4*u₁.width := by rw [width]; ring
  have hv : (o.radius/2)⁻¹ < ‖(u₁.digit:ℂ)-t‖ := by linarith [h.1,h.2]
  have hw : u₁.angle t ≠ 0 := inv_ne_zero (norm_pos_iff.mp ((inv_pos.mpr hp).trans hv))
  refine ⟨?_,(cone (k := -u₁.digit) (T := u₁.width) hw ?_ ?_).1⟩
  · rw [angle,mem_ball_zero_iff,norm_inv,← inv_inv (o.radius/2)]
    exact inv_strictAnti₀ (inv_pos.mpr hp) hv
  · rw [u₁.recip,Int.cast_neg,show (u₁.digit:ℂ)-t + -(u₁.digit:ℂ) = -t by ring,norm_neg]
    exact hx.le
  rw [Int.cast_neg,abs_neg]
  linarith [h.1]

theorem Origin.Room.angle (h : u₁.Room) : AnalyticOnNhd ℂ u₁.angle (ball 0 u₁.width) := by
  intro t ht
  exact (analyticAt_const.fun_sub analyticAt_id).inv
    (by simpa only [u₁.recip,id_eq] using inv_ne_zero (h.valid ht).sector.1)

theorem Origin.Room.inputs (h : u₁.Room) :
    Inputs (fun _ => Qzero) (fun _ => univ) u₁.angle (ball 0 u₁.width) o.scale := by
  refine ⟨isOpen_ball,fun _ _ => Or.inl ⟨rfl,rfl⟩,?_,h.angle,
    fun _ ht => ball_subset_ball o.valid.fits (h.valid ht).small,fun _ ht => (h.valid ht).sector⟩
  rintro ⟨t,z⟩ ht
  exact (quadratic_family u₁.width).joint _ ht

theorem Origin.Room.analytic (h : u₁.Room) :
    AnalyticOnNhd ℂ (uncurry u₁.baseMap) (ball 0 u₁.width ×ˢ ball 0 (1/2)) := by
  have hr := SignedFamily.signed o.valid.pick.right h.inputs
    (fun _ ht => o.valid.window (h.valid ht).small) (show SheetVertex.Sign 1 from Or.inl rfl)
  exact common_disk hr.normal hr.extends_on

end LeanLibrary.EscapePaths
