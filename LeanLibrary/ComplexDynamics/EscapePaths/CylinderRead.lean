module

public import LeanLibrary.ComplexDynamics.EscapePaths.FlowTransit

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


/-- Only integral translates that are actually available are compared.
The output strip needs room for at most three times the local bound. -/
structure CylinderRead (F Y U : ℂ → ℂ) (V S : Set ℂ) (s c : ℂ) (R : ℝ)
    (v p w z : ℂ) (k : ℕ) : Prop where
  left : w ∈ V
  bound : |w.re| < R
  steps : (k : ℝ) < R
  input : target (s*w+c) = v
  hit : F^[k] (Y w) = U z
  output : target (s*z) = p
  shift : ∀ i : ℕ, w+i ∈ V → F^[i] (Y w) = Y (w+i)
  extend : ∀ i : ℕ, (i:ℝ) < 3*R → z+i ∈ S ∧ F^[i] (U z) = U (z+i)

theorem signed_shift (hs : s = 1 ∨ s = -1) (w : ℂ) (m : ℕ) :
    target (s*(w+m)) = target (s*w) := by
  rcases hs with rfl|rfl
  · simpa using target_shift w m
  simpa [add_comm] using target_shift (-w) (-(m:ℤ))

theorem signed_order (hs : s = 1 ∨ s = -1)
    (h : target (s*w+c) = target (s*u+c)) :
    (∃ i : ℕ, u = w+i) ∨ ∃ i : ℕ, w = u+i := by
  obtain ⟨j,hj⟩ := target_diff h
  have he : ∃ j : ℤ, w = u+j := by
    rcases hs with rfl|rfl
    · exact ⟨j,by linear_combination hj⟩
    exact ⟨-j,by push_cast; linear_combination -hj⟩
  obtain ⟨m,hm⟩ := he
  rcases m with i|i
  · exact Or.inr ⟨i,by simpa using hm⟩
  left
  refine ⟨i+1,?_⟩
  rw [hm,Int.cast_negSucc,Nat.cast_succ]; ring

theorem CylinderRead.aligned {p' w' z' : ℂ}
    (h : CylinderRead F Y U V S s c R v p w z k)
    (h' : CylinderRead F Y U V S s c R v p' w' z' j)
    (hs : s = 1 ∨ s = -1) (hi : InjOn U S) (he : w' = w+i) :
    p = p' := by
  have hb : (i:ℝ) < 2*R := by
    have hu := (abs_lt.mp h'.bound).2
    rw [he,add_re,natCast_re] at hu
    linarith [(abs_lt.mp h.bound).1]
  obtain ⟨hm,hz⟩ := h.extend (i+j) (by push_cast; linarith [h'.steps])
  obtain ⟨hm',hz'⟩ := h'.extend k (by linarith [h.steps,Nat.cast_nonneg (α := ℝ) k])
  have ha := h.shift i (he ▸ h'.left)
  rw [← he] at ha
  have hh : z+(↑(i+j):ℂ) = z'+k := by
    apply hi hm hm'
    rw [← hz,← hz',← h.hit,← h'.hit,← ha,← iterate_add_apply,← iterate_add_apply,
      ← iterate_add_apply,show i+j+k = k+j+i by omega]
  rw [← h.output,← h'.output,← signed_shift hs z (i+j),hh,signed_shift hs]

theorem CylinderRead.unique {p' w' z' : ℂ}
    (h : CylinderRead F Y U V S s c R v p w z k)
    (h' : CylinderRead F Y U V S s c R v p' w' z' j)
    (hs : s = 1 ∨ s = -1) (hi : InjOn U S) : p = p' := by
  rcases signed_order hs (h.input.trans h'.input.symm) with ⟨i,hi'⟩|⟨i,hi'⟩
  · exact h.aligned h' hs hi hi'
  exact (h'.aligned h hs hi hi').symm

end LeanLibrary.EscapePaths
