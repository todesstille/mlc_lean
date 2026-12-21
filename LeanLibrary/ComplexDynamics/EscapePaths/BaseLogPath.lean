module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseExteriorPath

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

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}


def baseLogExterior := {u | runsAway Q₀ (target u)}

theorem escaping_nonzero (h : runsAway Q₀ z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨i,hi⟩ := (h.eventually (eventually_gt_atTop 0)).exists
  simp only [iterate_fixed base_planar.fixed,norm_zero,lt_self_iff_false] at hi

theorem base_log_ascent (h : u ∈ baseLogExterior) (M : ℝ) :
    ∃ v ∈ high M, JoinedIn baseLogExterior u v := by
  obtain ⟨k,hk⟩ := ((show runsAway Q₀ (target u) from h).eventually
    (eventually_gt_atTop 12)).exists
  have ha (n : ℕ) : AnalyticOnNhd ℂ (Q₀^[n]) univ := by
    induction n with
    | zero => exact analyticOnNhd_id
    | succ n ih =>
      rw [iterate_succ']
      exact base_entire.comp ih (fun _ _ => mem_univ _)
  obtain ⟨y,hy,q,hq⟩ := unbounded_superlevel (ha k) hk (Real.exp (2*Real.pi*M))
  have hr (t : J) : runsAway Q₀ (q t) := (runs_iff _ _ k).mp (base_large_norm (hq t))
  obtain ⟨f,hf,h₀,he⟩ := phase_path q.continuous (fun t => escaping_nonzero (hr t))
    (a := -u) q.source.symm
  have hh (t) : target (-f t) = q t := by simp [target,he]
  refine ⟨-f 1,?_,⟨⟨fun t => -f t,hf.neg⟩,by simp [h₀],rfl⟩,?_⟩
  · rw [← q.target,← hh,target_norm,Real.exp_lt_exp] at hy
    exact lt_of_mul_lt_mul_left hy (by positivity)
  intro t
  change runsAway Q₀ (target (-f t))
  rw [hh]
  exact hr t

theorem base_log_join (hu : runsAway Q₀ (target u)) (hv : runsAway Q₀ (target v)) :
    JoinedIn baseLogExterior u v := by
  let M := Real.log 12 / (2 * Real.pi)
  have he : high M ⊆ baseLogExterior := by
    intro w hw
    apply base_large_norm
    rw [target_norm,← Real.log_lt_iff_lt_exp (by norm_num)]
    exact (div_lt_iff₀' (by positivity)).mp hw
  obtain ⟨x,hx,hux⟩ := base_log_ascent hu M
  obtain ⟨y,hy,hvy⟩ := base_log_ascent hv M
  exact hux.trans ((((high_convex M).isPathConnected ⟨_,hx⟩).joinedIn _ hx _ hy).mono he |>.trans hvy.symm)

end LeanLibrary.EscapePaths
