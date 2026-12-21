module

public import LeanLibrary.ComplexDynamics.DropMass.LogSum

/-! DropMass — Retained. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DropMass

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion

open LeanLibrary.TransferLoss

variable {T κ K : ℝ} {q : ℕ → ℝ} {v y : ℕ → ℕ → ℝ} {l m N : ℕ}

open LeanLibrary.TruncatedMarks

variable {u : ℕ} {α : ℝ}

open LeanLibrary.LevelDebits

variable {f : ℕ → ℝ} {D c ρ L : ℝ} {F : Finset ℕ}

open LeanLibrary.DropPredecessors

open scoped Classical

open LeanLibrary.DropCover

/-- Both bounds are kept. The square-root rate uses the first, the
relative error uses the second. -/
structure Retained (q : ℕ → ℝ) (u n : ℕ) (L ρ D : ℝ) : Prop where
  initial : (∑ j ∈ explained q L ρ u n, Real.log (q j)) ≤
    min (delta q L ρ n) (2*L*(height q u)^2)
  tail : (∑ j ∈ rest q L ρ u n, Real.log (q j)) ≤
    min (mass q n/2) (n * Real.log (1 + (4*D*mass q n)/n))

theorem Retained.coarse (h : Retained q u n L ρ D) (hu : u ≤ n) :
    mass q n ≤ 2*mass q u + 4*L*(height q u)^2 := by
  linarith [split_mass q L ρ hu, h.initial.trans (min_le_right ..), h.tail.trans (min_le_left ..)]

theorem Retained.square (h : Retained q u n L ρ D) (hu : u ≤ n) (hL : 0 ≤ L)
    (hq : ∀ i, 1 ≤ q i) (hl : 1 ≤ mass q u) :
    mass q n ≤ (2+16*L)*(mass q u)^2 := by
  have hh : height q u ≤ 2*mass q u := by linarith [height_mass hq u]
  have hm := pow_le_pow_left₀ (zero_le_one.trans (height_one hq u)) hh 2
  nlinarith [h.coarse hu,mul_le_mul_of_nonneg_left hm hL]

theorem Retained.precise (h : Retained q u n L ρ D) (hu : u ≤ n) :
    mass q n - mass q u ≤ delta q L ρ n + n * Real.log (1 + (4*D*mass q n)/n) := by
  linarith [split_mass q L ρ hu, h.initial.trans (min_le_left ..), h.tail.trans (min_le_right ..)]

theorem log_cost (hq : ∀ i, 1 ≤ q i) (hn : 0 < n) (hF : F ⊆ Finset.range n)
    (hd : 0 ≤ D) (hs : ∑ i ∈ F, q i ≤ 4*D*mass q n)
    (hl : ∀ i < n, 8*(D+1)*Real.log (q i) ≤ q i) :
    (∑ j ∈ F, Real.log (q j)) ≤
      min (mass q n/2) (n * Real.log (1 + (4*D*mass q n)/n)) := by
  have hc := Finset.card_le_card hF
  rw [Finset.card_range] at hc
  refine le_min ?_ (padded hn hc hq hs)
  have he := Finset.sum_le_sum (s := F) fun i hi => hl i (Finset.mem_range.mp (hF hi))
  rw [← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 8*(D+1))
  linarith [mass_nonneg hq n]

end LeanLibrary.DropMass
