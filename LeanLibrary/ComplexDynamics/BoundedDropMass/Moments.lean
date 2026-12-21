module

public import LeanLibrary.ComplexDynamics.BoundedDropMass.Links

/-! BoundedDropMass — Moments. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedDropMass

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

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {L M G Z D μ ρ κ T K α : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

open LeanLibrary.TerminalTransfer

variable {p₀ : ℕ → ℕ} {v : ℕ → ℝ} {m : ℕ} {s : ℕ → ℝ}

open LeanLibrary.TerminalPath

open LeanLibrary.DropCover LeanLibrary.CopyLogScale

open LeanLibrary.LargeLastJump

open LeanLibrary.LevelDebits LeanLibrary.DropPredecessors LeanLibrary.RelativeAccuracy
open LeanLibrary.UniformCopyRate LeanLibrary.CopyDiameterLimit LeanLibrary.LastBlockJump
variable {q : ℕ → ℝ}

open LeanLibrary.LastJumpAccuracy

open LeanLibrary.DropMass
variable {f : ℕ → ℝ} {u : ℕ}

theorem squared_tail (hq : ∀ i, 1 ≤ q i) (hu : u ≤ n) :
    (mass q n - mass q u)^2 ≤ (n:ℝ)*(4 * ∑ j ∈ Finset.Ico u n, q j) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico u n) (fun _ => (1:ℝ))
    (fun j => Real.log (q j))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico] at hc
  have he := Finset.sum_le_sum (s := Finset.Ico u n) (fun j _ => log_square (hq j))
  rw [← Finset.mul_sum] at he
  rw [mass,mass,← Finset.sum_Ico_eq_sub _ hu]
  exact hc.trans (mul_le_mul (by exact_mod_cast Nat.sub_le n u) he
    (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity))

/-- A direct mixed moment estimate. The prefix is controlled at every
terminal site. Cauchy–Schwarz controls the terminal part itself. -/
theorem mixed (h : Drops q D n) (hd : 1 ≤ D) (hq : ∀ i, 1 ≤ q i) (hu : u ≤ n) :
    mass q n * (mass q n - mass q u) ≤
      (n:ℝ)*(Real.log D + 8)*(∑ j ∈ Finset.Ico u n, q j) := by
  have hp := Finset.sum_le_sum (s := Finset.Ico u n)
    (fun j hj => prefix_times h hd hq (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2)
  rw [← Finset.mul_sum,Finset.sum_Ico_eq_sub _ hu,← Finset.mul_sum,← Finset.mul_sum] at hp
  change mass q u * (mass q n - mass q u) ≤ _ at hp
  linarith [squared_tail hq hu]

theorem paid (h : Drops q D n) (hd : 1 ≤ D) (hq : ∀ i, 1 ≤ q i) (hp : 0 ≤ ρ)
    (hr : ρ < 1) (g : Predecessors q f u n L ρ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ Finset.Ico u n, q j ≤
      (n:ℝ)*cap D ρ + 2 * ∑ j ∈ Finset.Ico u n, f j := by
  have hh (j : ℕ) (hj : j ∈ Finset.Ico u n) : q j ≤ cap D ρ + 2*f j := by
    obtain ⟨hl,hn⟩ := Finset.mem_Ico.mp hj
    rcases g j hl hn with h1|⟨k,hk⟩
    · exact h1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact (link_cap h hd hq hp hr hn hk).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hf _)))
  have he := Finset.sum_le_sum hh
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,← Finset.mul_sum] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le n u) (Real.exp_pos _).le) le_rfl)

def cost (D ρ B : ℝ) := (Real.log D+8)*(cap D ρ+2*B)

theorem cost_pos (hd : 1 ≤ D) (hb : 0 ≤ B) (ρ : ℝ) : 0 < cost D ρ B := by
  have hl := Real.log_nonneg hd
  unfold cost cap
  positivity

theorem linear (h : Drops q D n) (hd : 1 ≤ D) (hq : ∀ i, 1 ≤ q i) (hp : 0 ≤ ρ)
    (hr : ρ < 1) (g : Predecessors q f u n L ρ) (hf : ∀ i, 0 ≤ f i)
    (hb : ∑ j ∈ Finset.Ico u n, f j ≤ B*mass q n)
    (hh : ∀ i < n, 4 ≤ q i) (hu : u ≤ n) (hn : 0 < n) :
    mass q n - mass q u ≤ cost D ρ B * (n:ℝ) := by
  have he := (paid h hd hq hp hr g hf).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mass_lower hh) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hb (by norm_num)))
  have hl := Real.log_nonneg hd
  have hm := (mixed h hd hq hu).trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by exact_mod_cast hn : 0 < (n:ℝ)) (mass_lower hh))
  exact hm.trans_eq (by unfold cost cap; ring)

end LeanLibrary.BoundedDropMass
