module

public import LeanLibrary.ComplexDynamics.PhysicalTransfer.System

/-! PhysicalTransfer — Matching. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalTransfer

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

variable {A : System}

/-- The every-lift form of comparison across the prescribed straightening.
No canonical lift away from a small marked disk is assumed. -/
def Cost (P : Plane) (i b j n : ℕ) (C w : ℝ) :=
  ∀ c ∈ P.X i n, ∀ M, exp M = P.mark b j (P.straighten i b c) →
    Linked (P.mark i j c) M C w

def Match (P : Plane) (i b j n : ℕ) (C w : ℝ) :=
  Matches (P.X i n) (P.X b n) (P.mark i j) (P.mark b j) C w

theorem Cost.matching (g : Cost P i b j n C w) (hb : i < b)
    (hn : b ≤ n) (hc : C ≤ E) : Match P i b j n E w := by
  intro c hx
  have hh : P.straighten i b c ∈ P.X b n := by
    rw [← P.image hb hn]
    exact mem_image_of_mem _ hx
  refine ⟨_,hh,fun M hm => ?_⟩
  obtain ⟨L,D,he,hp,hd⟩ := g c hx M hm
  exact ⟨L,D,he,hp,hd.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem Valid.stay (h : Valid A P n) (hi : i < b) (hb : b < j) (hn : j ≤ n)
    (hw : 1 ≤ w) (g : Match P i b j n A.C w) :
    (P.rad b j n)⁻¹ - (margin A.C A.t)⁻¹*w ≤ (P.rad i j n)⁻¹ := by
  apply (h.read (hi.trans hb) hn).stay (h.read hb hn) A.one A.small A.cap hw
    (P.rad_pos i hn) (P.rad_pos b hn) _ g
  exact fun _ hx => multiplier_ne (P.drop b).main.2 (Nat.sub_le_sub_right hn b) hx

theorem Valid.parent (h : Valid A P n) (hb : b ≤ j) (hn : j+1 ≤ n)
    (hr : P.rad b (j+1) n ≤ A.t) (g : Match P i b j n A.C w) :
    Parent (P.X i n) (P.mark i j) (turnLog (P.angle j)) A.C w (P.rad b (j+1) n)
      (P.q j) := by
  have hg := h.tail (show b ≤ n by omega)
  obtain ⟨s,e⟩ := A.estimates hg.1 hg.2
  have he : j+1-b = j-b+1 := by omega
  have ha : (P.drop b).angle (j-b) = P.angle j := by
    rw [P.angle_drop,Nat.add_sub_of_le hb]
  intro c hc
  obtain ⟨y,hy,hg'⟩ := g c hc
  have hm := multiplier_ne (P.drop b).main.2 (show j-b ≤ n-b by omega) hy
  refine ⟨_,hg' _ (exp_log hm),?_⟩
  unfold Plane.rad at hr ⊢
  rw [he] at hr ⊢
  obtain ⟨_,_,hl,hd⟩ := e.previous (j-b) (n-b) (by omega) le_rfl hr y hy
  simp only [ha] at hl hd
  have hx := point_le (P.drop b).main.2 (show j-b+1 ≤ n-b by omega) hy
  have hq := P.q_pos j
  have h4 : 4 ≤ A.C := by linarith [A.eight,A.bound]
  have h0 : 0 ≤ A.C := by linarith
  constructor
  · apply hl.trans
    unfold Plane.q at hq ⊢
    exact mul_le_mul A.bound (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hx hq.le) 2) (sq_nonneg _) h0
  · exact hd.trans (div_le_div_of_nonneg_right (mul_le_mul h4 hx (norm_nonneg _) h0)
      (sq_nonneg _))

end LeanLibrary.PhysicalTransfer
