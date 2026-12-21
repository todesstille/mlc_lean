module

public import LeanLibrary.ComplexDynamics.FullSheetOscillation.Result

/-! Pair each outer slope with one and only one inner dyadic slope. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlopeReindexing










open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays
variable {e M β : ℂ} {p n m : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e)) (b : Bool)

/-- Start at a sheet bearing the inner slope of depth n+1.
Invert the switch, then invert n steps of the repeated outer digit. -/
def splice (d : 𝓕) : ℕ → 𝓕
  | 0 => reorder A (d,!b)
  | n+1 => reorder A (splice d n,b)

theorem unique {d f : 𝓕} (he : splice A b d n = splice A b f m) :
    d = f ∧ n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [splice,splice] at he
      exact ⟨congrArg Prod.fst ((reorder A).injective he),rfl⟩
    | succ m =>
      rw [splice,splice] at he
      have hh : (!b) = b := congrArg Prod.snd ((reorder A).injective he)
      cases b <;> contradiction
  | succ n ih =>
    cases m with
    | zero =>
      rw [splice,splice] at he
      have hh : b = (!b) := congrArg Prod.snd ((reorder A).injective he)
      cases b <;> contradiction
    | succ m =>
      rw [splice,splice] at he
      obtain ⟨hd,hk⟩ := ih (m:=m) (congrArg Prod.fst ((reorder A).injective he))
      exact ⟨hd,congrArg Nat.succ hk⟩

theorem reached (d : 𝓕) (hn : bit A ((up A)^[n] d) ≠ b) :
    ∃ f m, splice A b f m = d := by
  induction n generalizing d with
  | zero =>
    rw [iterate_zero_apply] at hn
    have hh : bit A d = !b := by cases b <;> cases he : bit A d <;> simp_all
    exact ⟨up A d,0,by rw [splice,← hh,up_bit]⟩
  | succ n ih =>
    by_cases h : bit A d = b
    · rw [iterate_succ_apply] at hn
      obtain ⟨f,m,hm⟩ := ih (up A d) hn
      exact ⟨f,m+1,by rw [splice,hm,← h,up_bit]⟩
    · have hh : bit A d = !b := by cases b <;> cases he : bit A d <;> simp_all
      exact ⟨up A d,0,by rw [splice,← hh,up_bit]⟩

end LeanLibrary.SlopeReindexing
