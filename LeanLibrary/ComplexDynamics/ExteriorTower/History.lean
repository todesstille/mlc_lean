module

public import LeanLibrary.ComplexDynamics.LocalExteriorLift.Result

public import LeanLibrary.ComplexDynamics.SatelliteCrossing.Result

/-! Identify the lifted escape test on every designated physical rotation chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorTower

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

open LeanLibrary.SignedFatouSheet
variable {Γ : ℂ → Set ℂ} {α : ℂ → ℂ}

open LeanLibrary.LocalExteriorLift
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition
open LeanLibrary.PhysicalDiskTower LeanLibrary.HyperbolicComponents
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteCrossing
variable {W : List (ℂ × ℤ)} {T : List ℤ} {ang : ℕ → ℚ} {mH : ℕ → Set ℂ}
variable {roots : ℕ → ℂ} {words : ℕ → List ℤ} {Q : ℂ → ℂ} {i j : ℕ}

def top (W : List (ℂ × ℤ)) : List ℤ → List (ℂ × ℤ)
  | [] => W
  | m::T => top ((1,m)::W) T

def bottom (W : List (ℂ × ℤ)) : List ℤ → List (ℂ × ℤ)
  | [] => W
  | m::T => top ((-1,m)::W) T

def history (words : ℕ → List ℤ) : ℕ → List (ℂ × ℤ)
  | 0 => []
  | 1 => top [] (words 0)
  | n+2 => bottom (history words (n+1)) (words (n+1))

theorem append_top (h : Generated R Y r K W F Ω α D) (ht : LargeList K T) :
    ∃ G Γ E', Generated R Y r K (top W T) G Γ (α ∘ fractions T) E' := by
  induction T generalizing F Ω W α D with
  | nil => exact ⟨_,_,_,h⟩
  | cons m T ih =>
    have hp := h.push (s := 1) (Or.inl rfl) (ht m (by simp))
    rw [show parameter F r 1 m = fraction m by funext v;simp [parameter]] at hp
    exact ih hp fun k hk => ht k (List.mem_cons_of_mem _ hk)

theorem append_bottom (h : Generated R Y r K W F Ω α D) (ht : LargeList K (m::T)) :
    ∃ G Γ E', Generated R Y r K (bottom W (m::T)) G Γ
      (gamma F r α ∘ fractions (m::T)) E' := by
  have hp := h.push (s := -1) (Or.inr rfl) (ht m (by simp))
  rw [show parameter F r (-1) m = chi F r ∘ fraction m by
    funext v;norm_num [parameter,digit]] at hp
  exact append_top hp (T := T) fun k hk => ht k (List.mem_cons_of_mem _ hk)

def Presented (R Y : Operator) (r K : ℝ) (words : ℕ → List ℤ) (n : ℕ) (Q : ℂ → ℂ) :=
  if n = 0 then Q = id else ∃ F Ω α D,
    Generated R Y r K (history words n) F Ω α D ∧ Q = gamma F r α

theorem append_word (h : Presented R Y r K words n Q)
    (ht : LargeList K (m::T)) (hw : words n = m::T) :
    ∃ G Γ E', Generated R Y r K (history words (n+1)) G Γ
      (Q ∘ fractions (m::T)) E' := by
  cases n with
  | zero =>
    rw [Presented,ite_eq_left rfl] at h
    rw [history,hw,h]
    exact append_top Generated.start_family ht
  | succ n =>
    rw [Presented,ite_eq_right (Nat.succ_ne_zero _)] at h
    obtain ⟨F,Ω,α,D,h,rfl⟩ := h
    rw [history,hw]
    exact append_bottom h ht

end LeanLibrary.ExteriorTower
