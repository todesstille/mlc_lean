module

public import LeanLibrary.ComplexDynamics.EscapePaths.PanelFlight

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


def Calibration.edge (e : Calibration) := Real.exp (-2*Real.pi*(max 13 (e.profile.H+1)))

theorem Calibration.edge_pos (e : Calibration) : 0 < e.edge := Real.exp_pos _

theorem cylinder_norm_signed (hs : SheetVertex.Sign s) (w : ℂ) :
    ‖cylinder s w‖ = Real.exp (-2*Real.pi*(s.re*w.im)) := by
  have he : cylinder s w = target (-(s*w)) := by
    unfold cylinder CylinderProjection.factor target turn
    congr 1; ring
  rw [he,target_norm,neg_im,mul_im]
  rcases hs with rfl|rfl <;> simp

theorem Calibration.edge_high (e : Calibration) (hs : SheetVertex.Sign s)
    (hw : ‖cylinder s w‖ < e.edge) :
    13 < s.re*w.im ∧ e.profile.H+1 < s.re*w.im := by
  rw [cylinder_norm_signed hs,edge,Real.exp_lt_exp] at hw
  apply max_lt_iff.mp
  by_contra! h
  exact hw.not_ge (mul_le_mul_of_nonpos_left h (by have := Real.pi_pos; linarith))

theorem Calibration.cross (e : Calibration) (h : Based F S) (ha : e.right a)
    (hs : SheetVertex.Sign s) (hv : v ≠ 0) (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (ParabolicReturn.restriction (e.restriction F S a s)) v‖ < e.edge) :
    ∃ z w, a⁻¹.re-10006*e.time ≤ z.re ∧ z.re+2 ≤ a⁻¹.re-e.loss+1 ∧
      w ∈ CubicLog.strip ∧
      Trip F a e.time (e.strip F S a s z) (e.strip F S a s w) ∧
      turn (-LocatedReturn.angle F a s)*cylinder s z = v ∧
      cylinder s w = normalizeValue (ParabolicReturn.restriction (e.restriction F S a s)) v := by
  obtain ⟨hb,E,he,hr,hl,N,t,r,ht,fr,sa⟩ :=
    e.valid.parent h ha.1 ha.2.1 ha.2.2 hs
  let b := LocatedReturn.angle F a s
  let x := criticalValue*v / turn (-b)
  have heq : turn (-b)*x = criticalValue*v := mul_div_cancel₀ _ (Complex.exp_ne_zero _)
  have hc : turn (-b)*x ∈ e.restriction F S a s '' collar := by
    rw [heq]
    exact image_mono ParabolicReturn.domain_sub
      (hb.based.contains (mem_ball_zero_iff.mpr hd))
  obtain ⟨i,w,hw,hy,hx,hx'⟩ := hr.lift_all hc
    (div_ne_zero (mul_ne_zero cv_nonzero hv) (Complex.exp_ne_zero _))
  have ho : cylinder s w = normalizeValue
      (ParabolicReturn.restriction (e.restriction F S a s)) v := by
    change ParabolicReturn.restriction _ (turn (-b)*x) = _ at hx'
    rw [normalizeValue,← heq,hx',mul_div_cancel_left₀ _ cv_nonzero]
  obtain ⟨hh,hu⟩ := e.edge_high hs (ho.symm ▸ hp)
  have hi := hw.2.2.resolve_left hh.not_ge
  subst i
  obtain ⟨z,hz,hz',hg,hm⟩ := panel_flight fr sa hs hl ht hw.1 hu hy
  refine ⟨z,w,hz,hz',hw.1,hg,?_,ho⟩
  rw [hr.marked _ _ hw hy,hm] at hx
  apply mul_left_cancel₀ cv_nonzero
  rw [← heq,← hx]
  ring

end LeanLibrary.EscapePaths
