module

public import LeanLibrary.ComplexDynamics.EscapePaths.WholeDomain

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

theorem based_zero (hb : Based g S) (hx : z ∈ ball (0:ℂ) (1/2)) (he : g z = 0) : z = 0 := by
  have hz := hb.contains hx
  rcases hb with ⟨rfl,_⟩|⟨φ,hφ,rfl⟩
  · have hh : z * (1+(27/16)*z) = 0 := by rw [← he]; unfold Qzero; ring
    rcases mul_eq_zero.mp hh with h|h
    · exact h
    have hu : z = -16/27 := by linear_combination (16/27)*h
    rw [hu,mem_ball_zero_iff] at hx
    norm_num at hx
  obtain ⟨x,hx',rfl⟩ := hz
  have hm : InouShishikura.model x = 0 := (hφ.equation hx').symm.trans he
  rcases mul_eq_zero.mp hm with hn|hn
  · rw [hn,hφ.normal.map_zero]
  have hv : (1:ℂ) + x = 0 := by exact of_not_not fun hh => (pow_ne_zero 2 hh) hn
  exfalso
  exact excluded_point (by rw [← (show x = -1 by linear_combination hv)];exact hx')

theorem Sheet.contains_disk (s : Sheet F D) (d : DisksAt F D 1)
    (hb : Based g S) (he : F =ᶠ[𝓝 0] normalizeValue g) :
    ball (0:ℂ) (27/8) ⊆ D ∧ EqOn F (normalizeValue g) (ball 0 (27/8)) := by
  apply s.includes d isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) _ he
  · intro z hz hn
    have hl := based_zero hb (scale_small (mem_ball_zero_iff.mp hz))
      ((div_eq_zero_iff.mp hn).resolve_right cv_nonzero)
    rw [(mul_eq_zero.mp hl).resolve_left cv_nonzero]
    exact s.inside
  intro z hz
  have ha := hb.analytic _ (hb.contains (scale_small (mem_ball_zero_iff.mp hz)))
  exact (ha.comp (f := fun z : ℂ => criticalValue*z)
    (analyticAt_const.fun_mul analyticAt_id)).div_const

theorem StageLimit.disk (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)), G p.1 p.2 = (f₀ p.1).localAction p.2) :
    ball (0:ℂ) (27/8) ⊆ D ∧ EqOn F (normalizeValue g) (ball 0 (27/8)) :=
  s.contains_disk d h.based (h.matching s b he)

end LeanLibrary.EscapePaths
