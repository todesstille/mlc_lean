module

public import LeanLibrary.ComplexDynamics.TerminalGuarantees.Rules

/-! TerminalGuarantees — Result. -/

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

/-- The rules include the ability to initialize at a maximizing pair and
to read every pair which is still retained at the last time. -/
def Deformation (u w t : ℕ → ℝ) (T : ℝ) (m h r : ℕ) (D : ℝ) :=
  ∃ keep, Rules t m h r D keep ∧
    (∀ Z, Best u t T m h Z → 0 < Z →
      ∃ l v, legal u t T m h l v ∧ value t m l v = Z ∧ keep 0 l v) ∧
    ∀ l v, m ≤ l → l < h → 0 ≤ v → v ≤ t l → keep r l v → T+v ≤ w l

theorem terminal {w : ℕ → ℝ} {a b : ℝ}
    (ga : Best u t T m h a) (gb : Best w t T m h b)
    (g : Deformation u w t T m h r D) : a-b ≤ 2*D*r := by
  obtain ⟨keep,hk,hs,he⟩ := g
  have hh : carried t m h keep 0 a := by
    rcases le_or_gt a 0 with ha|ha
    · exact Or.inl ha
    obtain ⟨l,v,⟨hl,hh,hv,ht,_⟩,hz,hj⟩ := hs a ga ha
    exact Or.inr ⟨l,v,hl,hh,hv,ht,hj,hz.ge⟩
  rcases transport hk hh r le_rfl with hz|⟨l,v,hl,hh,hv,ht,hj,hz⟩
  · linarith [gb.nonneg]
  have hw := he l v hl hh hv ht hj
  linarith [gb.bound l v ⟨hl,hh,hv,ht,hw⟩]

/-- Part II, Proposition 6.1. The input ranges over the distant
intervals only, with the original signed difference of rows. -/
theorem far {K₀ C₂ : ℝ} (g : Settings A P n T κ) (hd : 1 ≤ d)
    (hk : K₀ ≤ K) (hc : 2*D*C₂ ≤ K)
    (move : ∀ i m h, i+1+d ≤ m → m < h → h ≤ n →
      K₀*ell P.q i ≤ (m:ℝ)-(i+1:ℕ) →
      ∃ r : ℕ, (r:ℝ) ≤ C₂*ell P.q i ∧
        Deformation (U P n (i+1)) (U P n i) (fun j => κ*P.q j) T m h r D) :
    Far P.q (row P n T κ) n d K := by
  intro i m h hl hm hh hs
  have hp := (ell_pos P.q_one i).le
  obtain ⟨r,hr,hg⟩ := move i m h hl hm hh ((mul_le_mul_of_nonneg_right hk hp).trans hs)
  have he := terminal (actual g (by omega : i+1 < m) hh) (actual g (by omega : i < m) hh) hg
  rw [Finset.sum_sub_distrib]
  obtain ⟨keep,hk,_⟩ := hg
  have hd' := hk.positive
  exact he.trans ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*D)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hc hp))

end LeanLibrary.TerminalGuarantees
