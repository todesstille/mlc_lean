module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualPassage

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


/-- The nonzero root 4 is deleted only from the source plane of the
normalized quadratic. No finite passage to the inlet can meet it. -/
theorem base_formula (z : ℂ) : Q₀ z = z - z^2/4 := by
  simp only [normalizeValue,criticalValue,Qzero]
  ring

theorem base_four : Q₀ 4 = 0 := by rw [base_formula]; norm_num

theorem base_square (z : ℂ) : 1 - Q₀ z = (1-z/2)^2 := by rw [base_formula]; ring

theorem base_equal (h : Q₀ u = Q₀ v) : u = v ∨ u = 4-v := by
  have hh : (1-u/2)^2 = (1-v/2)^2 := by rw [← base_square,h,base_square]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
  · left; linear_combination -2 * he
  right; linear_combination -2 * he

theorem base_two (u : ℂ) : Two Q₀ u := by
  refine ⟨univ,univ_mem,?_⟩
  intro x _ y _ z _ hj hk
  rcases base_equal hj with h|h
  · exact Or.inl h
  rcases base_equal hk with he|he
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr (sub_right_inj.mp (h.symm.trans he)))

theorem base_bound : ball (0:ℂ) (27/8) ⊆ D₀ := by
  intro x hx hh
  have h : x = 4 := hh
  norm_num [h] at hx

theorem base_planar : Planar Q₀ D₀ := by
  have ha (z : ℂ) : AnalyticAt ℂ Q₀ z :=
    (analyticAt_id.fun_sub ((analyticAt_id.fun_pow 2).div_const (c := (4:ℂ)))).congr
      (Eventually.of_forall fun x => (base_formula x).symm)
  refine ⟨isClosed_singleton.isOpen_compl,fun z _ => ha z,by rw [base_formula]; norm_num,?_⟩
  intro u _ hu
  have hh : HasDerivAt Q₀ (1-2*u/4) u := by
    have hg := (hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const (4:ℂ))
    simpa using hg.congr_of_eventuallyEq (f₁ := Q₀) (Eventually.of_forall base_formula)
  rw [hh.deriv]
  intro hz
  have he : u = 2 := by linear_combination -2*hz
  apply hu.2
  rw [he,base_formula]
  norm_num

end LeanLibrary.EscapePaths
