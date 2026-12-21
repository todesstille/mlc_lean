module

public import LeanLibrary.ComplexDynamics.EscapePaths.ScaledPanel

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


variable {f' : Stage e.selection d}

theorem Stage.Valid.panel (h : f'.Valid t) (hv : v ≠ 0) (hd : ‖criticalValue*v‖ < 1/2)
    (hp : ‖normalizeValue (f'.baseMap t) v‖ < e.edge) :
    ∃ Z w, |(f'.angle t)⁻¹.re|-10006*e.time ≤ Z.re ∧
      Z.re+2 ≤ |(f'.angle t)⁻¹.re|-e.loss+1 ∧ w ∈ CubicLog.strip ∧
      Trip (f'.family (f'.angle t)) (f'.angle t) e.time (f'.inverseFatou t Z) (f'.inverseFatou t w) ∧
      f'.projection t Z = v ∧ f'.projection t w = f'.localMap t v := by
  obtain ⟨Z,w,hz,hz',hw,ht,hx,hy⟩ := e.signed_cross h.parent_based
    (ball_subset_ball e.selection.valid.fits h.small) h.sector
    (show SheetVertex.Sign (-1) from Or.inr rfl) hv hd hp
  rw [h.turn_eq] at hx
  exact ⟨Z,w,hz,hz',hw,ht,hx,congrArg (turn t * ·) hy⟩

def Stage.Spacious (f : Stage o d) (t : ℂ) :=
  f.Room ∧ t ∈ ball (0:ℂ) f.width ∧ ‖turn (f.angle t)‖ ≤ 2 ∧
    3+|o.loss|+10006*o.steps < f.reserve

theorem Stage.spacious (hf : Divergent (fun n => (f₀ n).toFrame)) (a : ℂ) :
    ∀ᶠ p in nearby a, (f₀ p.1).Spacious p.2 := by
  have ht := ((turn_deriv 0).continuousAt.tendsto.comp (Stage.angle_zero hf a)).norm
  rw [turn_jet.2.1,norm_one] at ht
  filter_upwards [Stage.eventually_room hf a,ht.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    tendsto_fst.eventually ((Stage.reserve_top hf).eventually
      (eventually_gt_atTop (3+|o.loss|+10006*o.steps)))] with p hp hh hu
  exact ⟨hp.1,hp.2,hh,hu⟩

theorem Stage.Spacious.terminal (h : u₀.Spacious t)
    (h₁ : |(u₀.angle t)⁻¹.re|-10006*o.steps ≤ z.re)
    (h₂ : z.re+2 ≤ |(u₀.angle t)⁻¹.re|-o.loss+1) :
    ∃ w, u₀.Placed t w ∧ |w.re| < u₀.reserve ∧ w.re ≤ -o.loss-2 ∧
      u₀.endTime t w = z := by
  have ht := (h.1.forward h.2.1).1
  have hb := h.1.long h.2.1
  have he := h.2.2.2
  have hl := he
  unfold reserve at hl
  let w := z-1-u₀.flight t
  have hw : u₀.endTime t w = z := by unfold endTime w; ring
  have hz : w.re = z.re-1-|(u₀.angle t)⁻¹.re| := by simp [w,ht]
  have ha := le_abs_self o.loss
  have hc := neg_le_abs o.loss
  have hn := Nat.cast_nonneg (α := ℝ) o.steps
  refine ⟨w,⟨h.1,h.2.1,by rw [hw]; constructor <;> linarith⟩,abs_lt.mpr ?_,by linarith,hw⟩
  constructor <;> linarith

end LeanLibrary.EscapePaths
