module

public import LeanLibrary.ComplexDynamics.LiftedFamily.Log

/-! Top steps continue the same fraction and bottom steps start a new one. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftedFamily

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem advance_top (d : Model F Ω r α) (e : Step F Ω r 1 m G Φ l μ C) :
    Model G (domains Φ) r (α ∘ fraction m) := by
  have he : parameter F r 1 m = fraction m := by funext v;simp [parameter]
  rw [← he]
  exact d.advance e

theorem advance_bottom (d : Model F Ω r α) (e : Step F Ω r (-1) m G Φ l μ C) :
    Model G (domains Φ) r (gamma F r α ∘ fraction m) := by
  have he : parameter F r (-1) m = chi F r ∘ fraction m := by
    funext v
    norm_num [parameter,digit]
  have h := d.advance e
  rw [he] at h
  exact h

theorem tail (reg : Regime C l μ r K) (d : Model F Ω r α) (hm : K < |(m:ℝ)|) :
    ∃ G Φ, Step F Ω r 1 m G Φ l μ C ∧ Model G (domains Φ) r (α ∘ fraction m) := by
  obtain ⟨G,Φ,he⟩ := reg.2.2 F Ω d.disk 1 (Or.inl rfl) m hm
  exact ⟨G,Φ,he,advance_top d he⟩

theorem head (reg : Regime C l μ r K) (d : Model F Ω r α) (hm : K < |(m:ℝ)|) :
    ∃ G Φ, Step F Ω r (-1) m G Φ l μ C ∧
      Model G (domains Φ) r (gamma F r α ∘ fraction m) := by
  obtain ⟨G,Φ,he⟩ := reg.2.2 F Ω d.disk (-1) (Or.inr rfl) m hm
  exact ⟨G,Φ,he,advance_bottom d he⟩

def fractions : List ℤ → ℂ → ℂ
  | [] => id
  | m :: w => fraction m ∘ fractions w

def LargeList (K : ℝ) (w : List ℤ) := ∀ m ∈ w, K < |(m:ℝ)|

theorem extend_list (reg : Regime C l μ r K) (d : Model F Ω r α)
    {w : List ℤ} (hw : LargeList K w) :
    ∃ G Δ, Model G Δ r (α ∘ fractions w) := by
  induction w generalizing F Ω α with
  | nil => exact ⟨F,Ω,d⟩
  | cons m w ih =>
    obtain ⟨G,Φ,_,d'⟩ := tail reg d (hw m (by simp))
    exact ih d' (fun k hk => hw k (List.mem_cons_of_mem _ hk))

theorem new_block (reg : Regime C l μ r K) (d : Model F Ω r α)
    {w : List ℤ} (hw : LargeList K (m::w)) :
    ∃ G Δ, Model G Δ r (gamma F r α ∘ fractions (m::w)) := by
  obtain ⟨_,_,_,d'⟩ := head reg d (hw m (by simp))
  exact extend_list reg d' (w := w) fun k hk => hw k (List.mem_cons_of_mem _ hk)

theorem first_block (reg : Regime C l μ r K)
    {w : List ℤ} (hw : LargeList K w) :
    ∃ G Δ, Model G Δ r (fractions w) :=
  extend_list reg (initial reg.1) hw

end LeanLibrary.LiftedFamily
