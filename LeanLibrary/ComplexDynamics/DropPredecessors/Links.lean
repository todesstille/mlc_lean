module

public import LeanLibrary.ComplexDynamics.DropPredecessors.Maximum

/-! DropPredecessors — Links. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DropPredecessors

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

structure Link (q : ℕ → ℝ) (L ρ : ℝ) (k j : ℕ) : Prop where
  prior : k < j
  window : (j:ℝ)-k ≤ L*Real.log (q k)
  power : q j ≤ (q k)^ρ

def Predecessors (q f : ℕ → ℝ) (u n : ℕ) (L ρ : ℝ) :=
  ∀ j, u ≤ j → j < n → q j ≤ 2*f j ∨ ∃ k, Link q L ρ k j

/-- Uniform in the length, the cut, the word and the distribution of
the far budget. The intervening exponent can be any ρ > α. -/
theorem predecessors (ha : 0 ≤ α) (hr : α < ρ) (hk : 1 ≤ K) (hc : 0 ≤ c) :
    ∃ Q : ℝ, 4 ≤ Q ∧ ∀ {q f : ℕ → ℝ} {u n d : ℕ} {D : ℝ},
      (∀ i < n, Q ≤ q i) → 1 ≤ d → Budget q f u n d K α c D →
        Predecessors q f u n (4*K) ρ := by
  obtain ⟨Q,hQ⟩ := eventually_atTop.1 (absorb (2*c*(4*K)*(2:ℝ)^α) hr)
  refine ⟨max 4 Q,le_max_left ..,?_⟩
  intro q f u n d D hq hd g j hu hn
  by_cases h : q j ≤ 2*f j
  · exact Or.inl h
  have hh := g.split j hu hn
  have hp := g.nonneg j
  have he : (nearSet q d K j).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty,mul_zero] at hh
    linarith
  obtain ⟨k,hk',hw,hl⟩ := near_max (q := q) (fun i hi =>
    (le_max_left ..).trans (hq i hi)) hd hk ha hn he
  refine Or.inr ⟨k,hk',hw,?_⟩
  have hb := hQ (q k) ((le_max_right ..).trans (hq k (hk'.trans hn)))
  linarith [mul_le_mul_of_nonneg_left hl hc]

def span (L ρ : ℝ) := L/(1-ρ)

theorem span_ge (hL : 0 ≤ L) (hp : 0 ≤ ρ) (hr : ρ < 1) : L ≤ span L ρ := by
  rw [span,le_div_iff₀ (by linarith : 0 < 1-ρ)]
  nlinarith


/-- The window charge telescopes along the path. Keeping the last
logarithm improves the coarse geometric-series bound. -/
def Charged (q : ℕ → ℝ) (L ρ : ℝ) (k j : ℕ) :=
  k < j ∧ (j:ℝ)-k ≤ span L ρ * (Real.log (q k) - Real.log (q j)) ∧ q j ≤ (q k)^ρ

theorem Link.charge (h : Link q L ρ k j) (hL : 0 ≤ L) (hr : ρ < 1)
    (hk : 0 < q k) (hj : 0 < q j) : Charged q L ρ k j := by
  have hl := Real.log_le_log hj h.power
  rw [Real.log_rpow hk] at hl
  have hh : 0 ≤ span L ρ := div_nonneg hL (by linarith)
  have he : span L ρ * (1-ρ) = L := div_mul_cancel₀ _ (by linarith : 1-ρ ≠ 0)
  refine ⟨h.prior,h.window.trans ?_,h.power⟩
  calc
    _ = span L ρ * ((1-ρ) * Real.log (q k)) := by rw [← mul_assoc,he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hh

theorem Charged.trans (h : Charged q L ρ k i) (g : Charged q L ρ i j)
    (hr : ρ < 1) (hi : 1 ≤ q i) : Charged q L ρ k j := by
  have hh := Real.rpow_le_rpow_of_exponent_le hi hr.le
  rw [Real.rpow_one] at hh
  exact ⟨h.1.trans g.1,by linarith [h.2.1,g.2.1],g.2.2.trans (hh.trans h.2.2)⟩

theorem Charged.link (h : Charged q L ρ k j) (hL : 0 ≤ L) (hr : ρ < 1)
    (hj : 1 ≤ q j) : Link q (span L ρ) ρ k j :=
  ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg hj))
    (div_nonneg hL (by linarith))),h.2.2⟩

end LeanLibrary.DropPredecessors
