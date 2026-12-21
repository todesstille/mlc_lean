module

public import LeanLibrary.ComplexDynamics.EscapePaths.BasePlane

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


theorem base_turn (u : ℂ) : turn (u+u) = turn u ^ 2 := by
  rw [turn,turn,mul_add,Complex.exp_add,pow_two]

theorem base_cover : RegularCover Q₀ D₀ := by
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp (values_open.mem_nhds hv)
    refine cover_disk base_planar.op base_planar.hol (mem_ball_self hr) hV ?_
    intro p _ hp
    have hn (z) (hz : z ∈ ball v r) : 1-z ≠ 0 := sub_ne_zero.mpr (hV hz).2.symm
    have hh : 1-p/2 ≠ 0 := by
      intro hx
      exact hn _ hp (by rw [base_square,hx]; simp)
    let w := HornContinuation.sheet (1-p/2)
    have hw : turn w = 1-p/2 := HornContinuation.projects hh
    obtain ⟨B,hB,hB₀,he⟩ := lift_turn isOpen_ball (convex_ball v r)
      (g := fun z => 1-z) (fun _ _ => analyticAt_const.fun_sub analyticAt_id)
      hn hp (show turn (w+w) = 1-Q₀ p by rw [base_turn,hw,base_square])
    let A (t : ℂ) := 2 * (1-turn (B t/2))
    have ha (z) (hz : z ∈ ball v r) : Q₀ (A z) = z := by
      suffices h : (1:ℂ) - Q₀ (A z) = 1 - z from sub_right_inj.mp h
      rw [base_square,show 1-A z/2 = turn (B z/2) by unfold A; ring,
        ← base_turn,add_halves,he _ hz]
    refine ⟨A,fun t ht => analyticAt_const.fun_mul (analyticAt_const.fun_sub
      ((turn_jet.1 _ (mem_univ _)).comp (f := fun z => B z/2) (hB t ht).div_const)),
      by unfold A; rw [hB₀,add_self_div_two,hw]; ring,?_,ha⟩
    intro z hz h
    exact (hV hz).1 ((ha z hz).symm.trans (by rw [show A z = 4 from h,base_four]))
  intro t ht
  have hh : t ∈ D₀ := by
    by_contra hn
    exact (show (D₀).indicator Q₀ t ∈ regular_values from ht).1 (indicator_of_notMem hn Q₀)
  exact (base_planar.hol t hh).congr
    ((base_planar.op.eventually_mem hh).mono fun _ hz => (indicator_of_mem hz Q₀).symm)

end LeanLibrary.EscapePaths
