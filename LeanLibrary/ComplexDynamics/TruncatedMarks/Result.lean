module

public import LeanLibrary.ComplexDynamics.TruncatedMarks.Parents

/-! TruncatedMarks — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TruncatedMarks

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

variable {T κ K : ℝ} {q : ℕ → ℝ} {u y : ℕ → ℕ → ℝ} {l m N : ℕ}

theorem Settings.shape (g : Settings A P n T κ) : Shape P.q κ (row P n T κ) n := by
  constructor
  · intro i j
    exact ⟨le_min (mul_pos g.pos (P.q_pos _)).le (le_max_left ..),min_le_left ..⟩
  intro i m j hi hm hj hp
  induction j, hm using Nat.le_induction with
  | base => exact g.previous hi.le hj hp
  | succ k hk ih =>
    have he := g.previous (show i ≤ k by omega) hj hp
    exact ih (by omega) (he.symm ▸ mul_pos g.pos (P.q_pos k))

theorem Settings.seed (g : Settings A P n T κ) (s : AtDepth A d)
    (hj : d ≤ j) (hn : j ≤ n) : row P n T κ (j-d) j = κ*P.q j := by
  apply g.full (j-d) hn
  have hh := s g.valid (show j-d+d ≤ n by omega)
  rwa [Nat.sub_add_cancel hj] at hh

theorem Settings.detect (g : Settings A P n T κ) (hj : j ≤ n)
    (h : κ*P.q j/2 ≤ row P n T κ i j) :
    P.rad i j n ≤ A.t ∧ P.rad i j n ≤ (2/κ)/P.q j := by
  have hh : κ*P.q j/2 ≤ max 0 (U P n i j-T) := h.trans (min_le_right ..)
  have hp := mul_pos g.pos (P.q_pos j)
  have he : κ*P.q j/2 ≤ U P n i j-T :=
    (le_max_iff.mp hh).resolve_left (by linarith)
  have hu : T ≤ U P n i j := by linarith
  refine ⟨(inv_le_inv₀ A.small (P.rad_pos i hj)).mp (g.read.trans hu),?_⟩
  apply (u_bound P i hj (div_pos (by norm_num) g.pos)).mp
  rw [div_div_eq_mul_div,mul_comm (P.q j)]
  linarith [g.threshold]

/-- Increasing the lower denominator threshold after fixing (T,κ)
preserves both parameters in the analytic hypotheses. -/
theorem settings (A : System) (ht : A.t⁻¹ ≤ T) (hk : 0 < κ) (hl : 2*κ ≤ 1/8)
    (hs : Signed P.angle n) (hq : High (max A.Q (T/κ)) P.angle n) :
    Settings A P n T κ := by
  refine ⟨⟨hs,fun i hi => (le_max_left ..).trans_lt (hq i hi)⟩,ht,hk,hl,?_⟩
  intro i hi
  rw [mul_comm]
  exact (div_le_iff₀ hk).mp ((le_max_right ..).trans (hq i hi).le)

end LeanLibrary.TruncatedMarks
