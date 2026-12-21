module

public import LeanLibrary.ComplexDynamics.UniformCopyRate.Inputs

/-! UniformCopyRate — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformCopyRate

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

open LeanLibrary.DropMass

variable {s : ℕ → ℝ} {a : ℝ}

open LeanLibrary.CopyLogScale

open LeanLibrary.LastBlockJump

open LeanLibrary.SatelliteShrinking

def UniformRate (Q c B : ℝ) :=
  ∀ {P : Plane} {n}, Signed P.angle n → High Q P.angle n →
    diam (levelLocus P.sectors n) ≤ B * Real.exp (-(c * Real.sqrt (mass P.q (n+1))))

/-- Theorem A. Every choice, including the small-length constants, is
uniform over the heights, signs, and arbitrarily large drops. -/
theorem theorem_A (g : Inputs A d B) (hd : 2 ≤ d) (ht : A.t⁻¹ ≤ T)
    (hp : 0 < κ) (hl : 2*κ ≤ 1/8) (ha : 0 ≤ α) (hr : α < 1)
    (losses : LossBounds d Q T κ K C α) :
    ∃ Q' c M : ℝ, 4 ≤ Q' ∧ 0 < c ∧ 0 < M ∧ UniformRate Q' c M := by
  let ρ := (α+1)/2
  have hr' : ρ < 1 := by unfold ρ; linarith
  obtain ⟨q,hq,hw⟩ := prepare g (by omega) ht hp hl ha
    (by unfold ρ; linarith : α < ρ) hr' losses
  refine ⟨q,rate A K ρ,Real.exp (allowance A B κ),hq,rate_pos A losses.k hr',
    Real.exp_pos _,?_⟩
  intro P n hs hz
  have p := hw hs hz
  obtain ⟨s,e⟩ := A.estimates p.valid.1 p.valid.2
  rw [← Real.exp_add,← sub_eq_add_neg,← Real.log_le_iff_le_exp (diam_pos e le_rfl)]
  rcases le_or_gt n d with hn|hn
  · apply (short_log p.valid e g.short g.positive hn p.valid.2).trans
    apply sub_le_sub (le_max_left ..)
    linarith [rate_basic p.valid K ρ,mass_one p.valid le_rfl]
  obtain ⟨i,hi⟩ := p.location hn
  exact long_rate p.valid e p.large (g.compare p.valid) g.start hd hn losses.k hr' hp hi B

theorem shrinking (g : UniformRate Q c B) (hq : 4 ≤ Q) (hc : 0 < c)
    (u : UnitTail P) (h : ∀ i, Q < P.q i) :
    Shrinks P.sectors := by
  have hm : Tendsto (fun n => mass P.q (n+1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    exact Eventually.of_forall fun i => le_trans
      (show (i:ℝ) ≤ ((i+1:ℕ):ℝ) by simp) (mass_lower fun j _ => hq.trans (h j).le)
  have he := (Real.tendsto_sqrt_atTop.comp hm).const_mul_atTop hc
  have hd := (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp he)).const_mul B
  have ht : Tendsto (fun n => B*Real.exp (-(c*Real.sqrt (mass P.q (n+1))))) atTop (𝓝 0) := by
    simpa only [Real.exp_neg,Function.comp_def,mul_zero] using hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => diam_nonneg) (fun n => g (u n) (fun i _ => h i))

theorem local_tail (g : UniformRate Q c B) (hq : 4 ≤ Q) (hc : 0 < c)
    (b : ℕ) (u : UnitTail (P.drop b)) (h : ∀ i, Q < (P.drop b).q i) :
    Conclusion P :=
  preliminary ((P.shrink_drop b).mpr (shrinking g hq hc u h))

/-- The only heights of the rotation estimate needed here are
2 through d+1. Height one is already a consequence of the primary proof. -/
theorem fixed_inputs (g : Across Q C) (hd : 0 < d)
    (h : ∀ i, 0 < i → i ≤ d → LeanLibrary.FiniteLimbScale.RotationUpper i 1) :
    ∃ (A : System) (B : ℝ), Inputs A d B :=
  inputs g hd (sizes h)

end LeanLibrary.UniformCopyRate
