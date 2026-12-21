module

public import LeanLibrary.ComplexDynamics.EscapePaths.MovingTip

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


def insideBand (R L : ℝ) := {w : ℂ | L < w.re ∧ w.re < R-L}

theorem band_convex (R L : ℝ) : Convex ℝ (insideBand R L) :=
  (far_convex L).inter (convex_halfSpace_lt Complex.reLm.isLinear _)

structure AbelBand (F U : ℂ → ℂ) (R : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ U (insideBand R 0)
  bounded : ∀ w ∈ insideBand R 0, ‖U w‖ ≤ 2
  step : ∀ w ∈ insideBand R 0, w+1 ∈ insideBand R 0 → U (w+1) = F (U w)

theorem insideBand.disk (hw : w ∈ insideBand R L) : ball w L ⊆ insideBand R 0 := by
  intro u hu
  have he := (abs_re_le_norm (u-w)).trans_lt (by rwa [← dist_eq_norm])
  rw [sub_re] at he
  obtain ⟨hl,hr⟩ := abs_lt.mp he
  obtain ⟨h₁,h₂⟩ := hw
  constructor <;> linarith

theorem AbelBand.increment (h : AbelBand F U R) (hw : w ∈ insideBand R L) (hl : 1 < L) :
    ‖F (U w) - U w‖ ≤ 4/L := by
  have hz := mem_ball_self (x := w) (zero_lt_one.trans hl)
  have hc : w+1 ∈ ball w L := by simpa [mem_ball,dist_eq_norm] using hl
  have hm : MapsTo U (ball w L) (closedBall (U w) 4) := by
    intro z ht
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [h.bounded _ (insideBand.disk hw ht),h.bounded _ (insideBand.disk hw hz)])
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (h.analytic.mono (insideBand.disk hw)).differentiableOn hm hc
  rw [← h.step w (insideBand.disk hw hz) (insideBand.disk hw hc)]
  simpa only [dist_eq_norm,add_sub_cancel_left,norm_one,mul_one] using he

theorem AbelBand.confined (h : AbelBand F U R) (hl : 1 < L)
    (hd : ∀ z ∈ sphere (0:ℂ) r, 4/L < ‖F z-z‖)
    (hu : u ∈ insideBand R L) (ha : ‖U u‖ < r) :
    ∀ w ∈ insideBand R L, ‖U w‖ < r := by
  have hh : insideBand R L ⊆ insideBand R 0 :=
    fun _ hw => insideBand.disk hw (mem_ball_self (zero_lt_one.trans hl))
  intro w hw
  by_contra! hle
  obtain ⟨z,hz,he⟩ := (band_convex R L).isPreconnected.intermediate_value hu hw
    (h.analytic.continuousOn.mono hh).norm ⟨ha.le,hle⟩
  exact (hd (U z) (by rwa [mem_sphere,dist_zero_right])).not_ge (h.increment hz hl)

end LeanLibrary.EscapePaths
