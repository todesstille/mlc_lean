module

public import LeanLibrary.ComplexDynamics.PetalProjection.Defs

public section

namespace LeanLibrary.PetalProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation

theorem band_iterate {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) (ht : Translates P) {w : ℂ} {m : ℕ}
    (hb : ∀ j ≤ m, w + j ∈ band P.width) :
    f^[m] (P.inv w) = P.inv (w+m) := by
  -- BEGIN PROOF
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := hb m (Nat.le_succ m)
    have hnext : w + m + 1 ∈ band P.width := by
      simpa only [Nat.cast_succ, ← add_assoc] using hb m.succ le_rfl
    have hstep := ht (w+m) (band_one.mpr ⟨hm, hnext⟩)
    rw [iterate_succ_apply', ih (fun j hj => hb j (hj.trans (Nat.le_succ m))), hstep,
      Nat.cast_succ, add_assoc]
  -- END PROOF

end LeanLibrary.PetalProjection
