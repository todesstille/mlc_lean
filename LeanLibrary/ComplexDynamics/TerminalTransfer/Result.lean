module

public import LeanLibrary.ComplexDynamics.TerminalTransfer.Passage

/-! TerminalTransfer — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalTransfer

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
variable {x y a L M X Y : ℂ} {Z D μ : ℝ} {l : ℕ}

open LeanLibrary.TerminalReciprocals

/-- The weaker relation suffices for both the inverse-radius induction
and the subsequent pointwise addition along a full matched path. -/
def Related (P : Plane) (i b n : ℕ) (D : ℝ) :=
  ∀ x ∈ P.X i n, ∃ y ∈ P.X b n,
    ‖(lastLog P i n x)⁻¹ - (lastLog P b n y)⁻¹‖ ≤ D

theorem Passage.related (g : Passage A P i b j Q t w) :
    Related P i b (j+1) (fee A.C*w) := by
  intro x hx
  obtain ⟨y,hy,hl⟩ := g.paired hx
  exact ⟨y,hy,g.bound hx hy hl⟩

theorem Passage.physical (g : Passage A P i b j Q t w)
    (hg : Cost P i b j (j+1) A.C w) (hx : x ∈ P.X i (j+1)) :
    ‖(lastLog P i (j+1) x)⁻¹ -
      (lastLog P b (j+1) (P.straighten i b x))⁻¹‖ ≤ fee A.C*w := by
  have hh : P.straighten i b x ∈ P.X b (j+1) := by
    rw [← P.image g.left (by have := g.right; omega)]
    exact mem_image_of_mem _ hx
  exact g.bound hx hh (hg x hx _ (exp_log
    (multiplier_ne (P.drop b).main.2 (Nat.sub_le_sub_right (Nat.le_succ j) b) hh)))

theorem Related.stay (h : Related P i b n D) :
    (Rlast P b n)⁻¹ - D ≤ (Rlast P i n)⁻¹ := by
  obtain ⟨x,hx,he⟩ := last_attained P i n
  obtain ⟨y,hy,hh⟩ := h x hx
  have hg := norm_le_norm_sub_add (lastLog P b n y)⁻¹ (lastLog P i n x)⁻¹
  rw [norm_sub_rev,norm_inv,norm_inv,he] at hg
  have hu := (inv_le_inv₀ (P.rad_pos b (le_refl n)) (norm_pos_iff.mpr (last_ne hy))).mpr
    (last_le hy)
  change (Rlast P b n)⁻¹ ≤ _ at hu
  linarith

theorem Related.trans (h : Related P i b n D) (g : Related P b k n C) :
    Related P i k n (D+C) := by
  intro x hx
  obtain ⟨y,hy,hl⟩ := h x hx
  obtain ⟨z,hz,hr⟩ := g y hy
  exact ⟨z,hz,(norm_sub_le_norm_sub_add_norm_sub _ (lastLog P b n y)⁻¹ _).trans
    (add_le_add hl hr)⟩

/-- Only one weight at a time is tested, and the constants are chosen
before the depth of the final block. -/
def Transfers (A : System) (Q δ C : ℝ) :=
  ∀ {P : Plane} {i b n : ℕ} {w : ℝ}, Valid A P n → High Q P.angle n →
    i < b → b+1 < n → 1 ≤ w →
    Match P i b (n-1) n A.C w → w*Rlast P b n ≤ δ →
    Related P i b n (C*w)

theorem transfers (A : System) : ∃ Q δ C, 0 < δ ∧ 0 < C ∧ Transfers A Q δ C := by
  obtain ⟨Q,t,g⟩ := control A
  refine ⟨Q,allowance A.C t,fee A.C,allowance_pos A.one g.pos,fee_pos A.one,?_⟩
  intro P i b n w h hq hi hb hw hm hs
  cases n with
  | zero => omega
  | succ j =>
    exact Passage.related (A := A) (Q := Q) (t := t) (w := w)
      ⟨g,h,hq,hi,by omega,hw,hm,hs⟩

end LeanLibrary.TerminalTransfer
