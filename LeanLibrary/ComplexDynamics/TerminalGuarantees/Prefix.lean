module

public import LeanLibrary.ComplexDynamics.TerminalGuarantees.Value

/-! TerminalGuarantees — Prefix. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalGuarantees

open Complex Function Set Filter Metric Topology
open LeanLibrary.SatellitePlanes LeanLibrary.PhysicalTransfer LeanLibrary.PhysicalCriterion
open LeanLibrary.FixedCopyStart LeanLibrary.SatelliteShrinking LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.UniformCopyRate LeanLibrary.FiniteLimbScale LeanLibrary.DropCover
variable {d n i j : ℕ} {Q C T κ K B ρ L α : ℝ} {A : System} {P : Plane}

open LeanLibrary.PreprintInputs
open LeanLibrary.TruncatedMarks LeanLibrary.LevelDebits
variable {m l h r : ℕ} {u t y : ℕ → ℝ} {D v : ℝ}
open LeanLibrary.TransferLoss

/-- If the terminal reciprocal hits the threshold, the preceding level
fills by the mark bound and every earlier one fills by orderedness. -/
theorem fill_prefix (g : Settings A P n T κ) (hi : i < j) (hj : j < l) (hl : l ≤ n)
    (hu : T ≤ U P n i l) : row P n T κ i j = κ*P.q j := by
  obtain _|l := l
  · omega
  have hh := g.full i (by omega : l ≤ n) (parent_radius g.valid (by omega) hl
    ((inv_le_inv₀ A.small (P.rad_pos i hl)).mp (g.read.trans hu)))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hx
  · exact hh
  exact g.shape.earlier i j l hi hx (by omega)
    (by rw [hh]; exact mul_pos g.pos (P.q_pos _))

/-- The maximum in (6.1), including zero, is the sum of the truncated row. -/
theorem actual (g : Settings A P n T κ) (hi : i < m) (hh : h ≤ n) :
    Best (U P n i) (fun j => κ*P.q j) T m h (∑ j ∈ Finset.Ico m h, row P n T κ i j) :=
  best (fun j => (g.shape.range i j).1) (fun _ => rfl)
    (fun _ _ hj hl hn hu => fill_prefix g (hi.trans_le hj) hl (hn.le.trans hh) hu)

end LeanLibrary.TerminalGuarantees
