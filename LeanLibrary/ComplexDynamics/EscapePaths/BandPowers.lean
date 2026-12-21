module

public import LeanLibrary.ComplexDynamics.EscapePaths.BandSize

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


theorem Stage.Placed.steps (h : u₀.Placed t w) (hf : u₀.Fits t F)
    (hi : u₀.Placed t (w+i)) :
    F^[i] (u₀.repelling (t,w)) = u₀.repelling (t,w+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc] at hi ⊢
    have hu : u₀.Placed t (w+i) := by
      refine ⟨h.1,h.2.1,?_⟩
      have ha := h.2.2.1
      have hb := hi.2.2.2
      simp only [endTime,add_re,one_re,natCast_re] at ha hb ⊢
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [iterate_succ_apply',ih hu,hu.abel hi]
    exact hf _ ((h.1.valid h.2.1).size hu.band)

theorem Stage.Early.steps (h : u₀.Early t z) (hf : u₀.Fits t F)
    (hi : u₀.Early t (z+i)) :
    F^[i] (u₀.attracting (t,z)) = u₀.attracting (t,z+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc] at hi ⊢
    have hu : u₀.Early t (z+i) := by
      refine ⟨h.1,h.2.1,?_⟩
      have ha := h.2.2.1
      have hb := hi.2.2.2
      simp only [add_re,one_re,natCast_re] at ha hb ⊢
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [iterate_succ_apply',ih hu,hu.abel hi]
    exact hf _ ((h.1.valid h.2.1).size hu.band)

def Stage.reserve (f : Stage o d) := (f.width - o.loss)/5

theorem Stage.reserve_top (hf : Divergent (fun n => (f₀ n).toFrame)) :
    Tendsto (fun n => (f₀ n).reserve) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [(Stage.growing hf).eventually (eventually_ge_atTop (5*b+o.loss))] with i hi
  unfold reserve; linarith

theorem Stage.Early.later (h : u₀.Early t z)
    (hz : z.re < u₀.reserve) (hi : (i:ℝ) < 3*u₀.reserve) :
    u₀.Early t (z+i) := by
  have hh := h.1.long h.2.1
  rw [(h.1.forward h.2.1).1] at hh
  have hu := h.2.2.1
  refine ⟨h.1,h.2.1,?_⟩
  simp only [add_re,one_re,natCast_re] at hu ⊢
  unfold reserve at hz hi
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

end LeanLibrary.EscapePaths
