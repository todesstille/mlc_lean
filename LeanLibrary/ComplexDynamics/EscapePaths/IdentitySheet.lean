module

public import LeanLibrary.ComplexDynamics.EscapePaths.AttachedLoop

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


/-- Jointly invert the perturbation of a right inverse after composing
with that right inverse. The resulting unperturbed map is the identity. -/
theorem identity_inj (hr : 0 < r)
    (hh : ∀ z ∈ closedBall v (2*r), AnalyticAt ℂ F z ∧ ‖F z-z‖ ≤ r/4) :
    InjOn F (ball v (r/2)) := by
  intro x hx y hy he
  let f (z : ℂ) := F z - z
  have hb : ball x r ⊆ closedBall v (2*r) := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hz,dist_triangle z x v])
  have ha : AnalyticOnNhd ℂ f (ball x r) := fun z hz => (hh _ (hb hz)).1.fun_sub analyticAt_id
  have hm : MapsTo f (ball x r) (closedBall (f x) (r/2)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    have h₁ : ‖f z‖ ≤ r/4 := (hh _ (hb hz)).2
    have h₂ : ‖f x‖ ≤ r/4 := (hh _ (hb (mem_ball_self hr))).2
    exact (norm_sub_le _ _).trans (by linarith)
  have hy' : y ∈ ball x r :=
    mem_ball.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle y v x,dist_comm v x])
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball ha.differentiableOn hm hy'
  rw [dist_eq_norm,dist_eq_norm,show f y - f x = x-y by unfold f; rw [he]; abel,
    norm_sub_rev y x,show r/2/r = 1/2 by field_simp] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

def lookup (G : ℕ → ℂ × ℂ → ℂ) (v : ℂ) (r : ℝ) (n : ℕ) (p : ℂ × ℂ) :=
  invFunOn (frozen G n p.1) (ball v (r/2)) p.2

theorem RootFamily.sheet_near (h : RootFamily a id (ball v (3*r)) G) (hr : 0 < r) :
    ∃ ρ > 0, ∀ᶠ n in atTop,
      MovingFlight.Sheet (frozen G n) (fun t => {x | t ∈ ball a ρ ∧ x ∈ ball v (r/2)}) := by
  obtain ⟨ρ,hρ,hh⟩ := near_disk (h.compact (fun _ _ => analyticAt_id)
    (isCompact_closedBall v (2*r)) (closedBall_subset_ball (by linarith)) (show 0 < r/4 by positivity))
  have hs : ball v (r/2) ⊆ closedBall v (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hh] with n hn
  refine ⟨fun _ _ hp => (isOpen_ball.prod isOpen_ball).eventually_mem hp,?_,?_,?_⟩
  · intro t z hz
    exact (hn t hz.1 z (hs hz.2)).1.comp (f := fun z => (t,z))
      (analyticAt_const.prod analyticAt_id)
  · intro t z hz
    exact (hn t hz.1 z (hs hz.2)).1.comp (f := fun t => (t,z))
      (analyticAt_id.prod analyticAt_const)
  intro t x hx y hy he
  exact identity_inj (F := frozen G n t) hr (fun z hz =>
    ⟨(hn t hx.1 z hz).1.comp (f := fun z => (t,z))
      (analyticAt_const.prod analyticAt_id),(hn t hx.1 z hz).2⟩) hx.2 hy.2 he

end LeanLibrary.EscapePaths
