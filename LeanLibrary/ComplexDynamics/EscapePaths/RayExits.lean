module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseRay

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


def runsAway (F : ℂ → ℂ) (z : ℂ) : Prop :=
  Tendsto (fun n : ℕ => ‖F^[n] z‖) atTop atTop

theorem runs_iff (F : ℂ → ℂ) (z : ℂ) (i : ℕ) :
    runsAway F (F^[i] z) ↔ runsAway F z := by
  simpa only [runsAway,iterate_add_apply] using
    (tendsto_add_atTop_iff_nat i (f := fun n : ℕ => ‖F^[n] z‖) (l := atTop))

theorem AbelPair.runs (h : AbelPair F D Y U L) (hi : w+i ∈ outlet L) :
    runsAway F (Y (w+i)) ↔ runsAway F (Y w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc] at hi ⊢
    have hu : w+i ∈ outlet L := by
      change (w+i+1).re < L at hi
      change (w+i).re < L
      simp only [add_re,one_re] at hi ⊢; linarith
    rw [← h.start _ hu hi,← ih hu]
    exact runs_iff F _ 1

theorem AbelPair.bound (h : AbelPair F D Y (outValue U) L)
    (hu : MarkedStrip.Parametrization g U) (hz : z ∈ inlet) :
    ¬ runsAway F (outValue U z) := by
  intro hr
  obtain ⟨i,hi⟩ := (hr.eventually (eventually_gt_atTop (27/20))).exists
  apply hi.not_ge
  clear hi hr
  induction i generalizing z with
  | zero => exact inlet_bound hu hz
  | succ i ih =>
    rw [iterate_succ_apply,h.end_eq _ hz]
    exact ih (by change 0 < (z+1).re; simp; linarith [show 0 < z.re from hz])

theorem AbelPair.reject_large (h : AbelPair F D Y (outValue U) L)
    (hu : MarkedStrip.Parametrization g U) (hs : s = 1 ∨ s = -1)
    (hw : w ∈ outlet L) (ht : runsAway F (Y w)) :
    target (s*w+c) ∉ filledDomain F D Y (outValue U) L s c := by
  intro hh
  have hn : target (s*w+c) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨_,u,hv,z,hz,k,he,hk,_⟩ := (mem_insert_iff.mp hh).resolve_left hn
  apply h.bound hu hz
  rw [← hk.value,runs_iff]
  rcases signed_order hs he with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact (h.runs hv).mpr ht
  exact (h.runs hw).mp ht

end LeanLibrary.EscapePaths
