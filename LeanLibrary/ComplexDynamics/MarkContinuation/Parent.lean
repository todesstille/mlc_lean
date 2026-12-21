module

public import LeanLibrary.ComplexDynamics.MarkContinuation.Guard

/-! MarkContinuation — Parent. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkContinuation

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.ParentLogExpansion

/-- A barrier at the parent, valid at the neutral last root. The input
is a bound for one lift per point. It may be chosen locally. -/
theorem parent_test {t : ℝ} (h : FromMain θ (H,r)) (e : RotationTree.Setup C l μ δ K)
    (hw : Blocks K θ w n) (d : Tower H θ w D δ n)
    (S : ∀ i, LevelSector (chainPeriod θ) H θ r i) (hi : i+1 < n)
    (ht : ‖turnLog (θ (i+1))‖ < t) (hd : t < ‖kappa‖*targetR δ)
    (hm : error δ*t ≤ 1/2)
    (hb : ∀ c ∈ levelLocus S (i+1), ∃ M, exp M = levelMultiplier S i c ∧
      ‖M‖ ≤ 1 ∧ ‖scaled (turnLog (θ i)) M ((θ i).den:ℝ)‖ < t/2) :
    radius S (i+1) (i+1) < t := by
  obtain ⟨b,g,hg,hs,_⟩ := (d.next i (by omega)).inverse
  have he := (hw i (by omega)).2.2
  rw [he] at hs
  have d₀ := d.nested (i := i) e hw hi
  have hi' := hw.short_angle e (show i < n by omega)
  have hc := hw.short_angle e hi
  have h₀ := anchor h.2 S (d.charts i (by omega)).node hi' (short d₀.small hi')
  have hn := (d.charts (i+1) hi.le).node
  have h₁ := advance h.2 hn hs d₀.pos le_rfl (analytic_multiplier (S := S) h.2 (le_refl i))
    (turn_jet.1.mono (subset_univ _)) h₀.2.2.2
    (show (θ (i+1):ℂ) ∈ upper (targetR δ) from ⟨hc,by simp⟩)
  refine (guard h.2 S hn hc ht (hd.le.trans d₀.small) hd
    (analytic_multiplier h.2 (Nat.le_succ i))
    (A := turn ∘ (fractions (w i) ∘ g))
    (fun u hu => (turn_jet.1 _ (mem_univ _)).comp (hs.analytic u hu)) h₁ ?_).1
  intro c hc' u hu ht₀ heq
  obtain ⟨M,hM,hM',hx⟩ := hb c hc'
  have hu' : ‖kappa * fractions (w i) (g u)‖ ≤ 1 := short d₀.small (hs.inside hu)
  have hL : M = kappa * fractions (w i) (g u) := by
    have hh : exp M = exp (kappa * fractions (w i) (g u)) := hM.trans heq
    exact (small_log hM').symm.trans ((congrArg log hh).trans (small_log hu'))
  have hE := (expand hg e.regime.1.small hu (hw.valid e.large (show i < n by omega))).2
  dsimp only [size] at hE
  rw [← hL,he,ht₀] at hE
  have hh := norm_le_norm_sub_add (kappa*u) (scaled (turnLog (θ i)) M ((θ i).den:ℝ))
  rw [ht₀,norm_sub_rev] at hh
  nlinarith [mul_le_mul_of_nonneg_right hm ((norm_nonneg _).trans ht.le)]

end LeanLibrary.MarkContinuation
