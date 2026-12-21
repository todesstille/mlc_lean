module

public import LeanLibrary.ComplexDynamics.DropPredecessors.Links

/-! DropPredecessors — Result. -/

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

/-- The endpoint is in the located prefix or is paid for by a far
loss. Equality k=j is allowed only in the second case. -/
theorem Predecessors.endpoint (h : Predecessors q f u n L ρ) (hL : 0 ≤ L)
    (hr : ρ < 1) (hq : ∀ i < n, 1 ≤ q i) (hu : u ≤ j) (hn : j < n) :
    ∃ k, (k < u ∨ (u ≤ k ∧ q k ≤ 2*f k)) ∧ (k = j ∨ Charged q L ρ k j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases h j hu hn with hj|⟨i,hi⟩
    · exact ⟨j,Or.inr ⟨hu,hj⟩,Or.inl rfl⟩
    have hg := hi.prior.trans hn
    have hc := hi.charge hL hr (zero_lt_one.trans_le (hq i hg)) (zero_lt_one.trans_le (hq j hn))
    by_cases he : i < u
    · exact ⟨i,Or.inl he,Or.inr hc⟩
    obtain ⟨k,hk,hp⟩ := ih i hi.prior (le_of_not_gt he) hg
    refine ⟨k,hk,Or.inr ?_⟩
    rcases hp with rfl|hp
    · exact hc
    exact hp.trans hc hr (hq _ hg)

theorem Predecessors.cover (h : Predecessors q f u n L ρ) (hL : 0 ≤ L)
    (hr : ρ < 1) (hq : ∀ i < n, 1 ≤ q i) (hu : u ≤ j) (hn : j < n) :
    (∃ k < u, Link q (span L ρ) ρ k j) ∨
    ∃ k ∈ Finset.Ico u n, q k ≤ 2*f k ∧ (k = j ∨ Link q (span L ρ) ρ k j) := by
  obtain ⟨k,he,hk⟩ := h.endpoint hL hr hq hu hn
  have hh := hk.imp_right fun g => g.link hL hr (hq _ hn)
  rcases he with he|⟨he,hp⟩
  · exact Or.inl ⟨k,he,hh.resolve_left (by omega)⟩
  have hkn : k < n := hh.elim (fun h => h.symm ▸ hn) (fun h => h.prior.trans hn)
  exact Or.inr ⟨k,Finset.mem_Ico.mpr ⟨he,hkn⟩,hp,hh⟩

end LeanLibrary.DropPredecessors
