module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadingSurface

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


structure AbelPair (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ) : Prop where
  left : MapsTo Y (outlet L) D
  right : MapsTo U inlet D
  start : ∀ w ∈ outlet L, w+1 ∈ outlet L → F (Y w) = Y (w+1)
  end_eq : ∀ z ∈ inlet, F (U z) = U (z+1)

theorem AbelPair.safe (h : AbelPair F D Y U L) (hz : z ∈ inlet) :
    U z ∉ transient F D := by
  rintro ⟨i,hi⟩
  apply hi
  clear hi
  induction i generalizing z with
  | zero => exact h.right hz
  | succ i ih =>
    rw [iterate_succ_apply,h.end_eq _ hz]
    exact ih (by change 0 < (z+1).re; simp; linarith [show 0 < z.re from hz])

theorem History.safe (h : History F D v p k) (hp : p ∉ transient F D) :
    v ∉ transient F D := by
  rintro ⟨i,hi⟩
  rcases lt_or_ge i k with hl|hl
  · exact hi (h.inside i hl)
  apply hp
  refine ⟨i-k,?_⟩
  rwa [← h.value,← iterate_add_apply,Nat.sub_add_cancel hl]

theorem AbelPair.shift_safe (h : AbelPair F D Y U L)
    (_hw : w ∈ outlet L) (hi : w+i ∈ outlet L) :
    Y w ∉ transient F D ↔ Y (w+i) ∉ transient F D := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc] at hi ⊢
    have hu : w+i ∈ outlet L := by
      change (w+i+1).re < L at hi
      change (w+i).re < L
      simp only [add_re,one_re] at hi ⊢; linarith
    rw [ih hu,← h.start _ hu hi]
    refine ⟨fun hn ht => hn ((transient_back F D).back _ (h.left hu) ht),?_⟩
    exact fun hn => History.safe (k := 1)
      ⟨by intro j hj; have : j = 0 := by omega
          subst j; exact h.left hu,rfl⟩ hn

theorem AbelPair.reject (h : AbelPair F D Y U L) (hs : s = 1 ∨ s = -1) (c : ℂ) :
    Rejects F D Y (outlet L) (filledDomain F D Y U L s c) s c := by
  intro w hw ht hh
  have hn : target (s*w+c) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨_,u,hu,z,hz,_,he,hk,_⟩ := (mem_insert_iff.mp hh).resolve_left hn
  have ha := hk.safe (h.safe hz)
  rcases signed_order hs he with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ((h.shift_safe hw hu).mpr ha) ht
  exact ((h.shift_safe hu hw).mp ha) ht

end LeanLibrary.EscapePaths
