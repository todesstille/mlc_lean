module

public import LeanLibrary.ComplexDynamics.RayClock.Patch

/-! RayClock — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

open LeanLibrary.RayDescent LeanLibrary.PrimaryRayPeriod
variable {i j : ℕ} {v : ℂ}

/-- The projected terminal arc can meet its return only at the two
prescribed endpoints. The shift bound is needed only for this test on
the final physical ray. -/
theorem only_ends {π R : ℂ → ℂ} {Y : Set ℂ} {l d : ℂ}
    (hq : 0 < q) (hu : exactDirection q u)
    (hY : ∀ z ∈ Y, marked c u z)
    (he : ∀ z ∈ Y, ∀ w ∈ Y, R (π z) = π w →
      ∃ i j : ℕ, i < j+q ∧ j < i+q ∧ (quadraticMap c)^[q+i] z = (quadraticMap c)^[j] w)
    (hlY : l ∈ Y) (hl : (quadraticMap c)^[q] l = d)
    (hg : ∀ z ∈ Y, potential c l ≤ potential c z ∧ potential c z ≤ potential c d)
    (hz : z ∈ Y) (hw : w ∈ Y) (hr : R (π z) = π w) : z = l ∧ w = d := by
  obtain ⟨i,j,hi,hj,hh⟩ := he z hz w hw hr
  have hh' := (terminal_step hq hu (hY z hz) (hY w hw) hh hi hj).2
  have hb : 2^q*potential c z ≤ 2^q*potential c l := by
    rw [← quadratic_height,← quadratic_height,hh',hl]
    exact (hg w hw).2
  have hp := le_antisymm ((mul_le_mul_iff_right₀ (by positivity)).mp hb) (hg z hz).1
  have heq : z = l := by
    have H := (hY z hz).2
    rw [hp,(hY l hlY).2] at H
    exact H.symm
  exact ⟨heq,hh'.symm.trans (by rw [heq,hl])⟩

/-- Two continuous inverse charts as in Figure 18 of Kapiamba (v1).
Only the common return point must agree on the seam. -/
theorem from_charts {A B : Set ℂ} {L V π R : ℂ → ℂ} {Γ : ℝ → ℂ} {p : ℝ}
    (hp : p ∈ Icc (0:ℝ) n) (hc : ContinuousOn Γ (Icc 0 (n+1:ℝ)))
    (ha : MapsTo Γ (Icc 0 p) A) (hb : MapsTo Γ (Icc p (n+1:ℝ)) B)
    (hL : ContinuousOn L A) (hV : ContinuousOn V B)
    (hpL : LeftInvOn π L A) (hpV : LeftInvOn π V B)
    (h₀ : L (Γ 0) = c) (hs : L (Γ p) = V (Γ p))
    (hr : ∀ s ∈ Icc (0:ℝ) n, R (Γ s) = Γ (s+1))
    (he : ∀ z ∈ (L '' A ∪ V '' B), ∀ w ∈ (L '' A ∪ V '' B),
      R (π z) = π w → related c z w)
    (hl : potential c (V (Γ n)) = b)
    (hd : potential c (V (Γ (n+1))) = 2^q*b)
    (ht : ∀ s ∈ Icc (n:ℝ) (n+1), b ≤ potential c (V (Γ s)) ∧ marked c u (V (Γ s))) :
    terminal q n c u b := by
  let γ : ℝ → ℂ := fun s => if s ≤ p then L (Γ s) else V (Γ s)
  have hn : p ≤ (n:ℝ)+1 := by linarith [hp.2]
  have h₁ (s) (h : s ≤ p) : γ s = L (Γ s) := by simp [γ,h]
  have h₂ (s) (h : p ≤ s) : γ s = V (Γ s) := by
    rcases eq_or_lt_of_le h with rfl|hs'
    · exact (h₁ _ le_rfl).trans hs
    simp [γ,hs'.not_ge]
  have H (s) (h : s ∈ Icc (0:ℝ) (n+1)) :
      γ s ∈ (L '' A ∪ V '' B) ∧ π (γ s) = Γ s := by
    rcases le_total s p with h'|h'
    · rw [h₁ _ h']
      have hm := ha (show s ∈ Icc 0 p from ⟨h.1,h'⟩)
      exact ⟨Or.inl (mem_image_of_mem L hm),hpL hm⟩
    rw [h₂ _ h']
    have hm := hb (show s ∈ Icc p (n+1:ℝ) from ⟨h',h.2⟩)
    exact ⟨Or.inr (mem_image_of_mem V hm),hpV hm⟩
  apply patch.lift
  refine ⟨γ,?_,(h₁ _ hp.1).trans h₀,?_,by rw [h₂ _ hp.2,hl],by rw [h₂ _ hn,hd],?_⟩
  · have H₁ : ContinuousOn γ (Icc 0 p) :=
      (hL.comp (hc.mono (Icc_subset_Icc le_rfl hn)) ha).congr (fun _ h => h₁ _ h.2)
    have H₂ : ContinuousOn γ (Icc p (n+1:ℝ)) :=
      (hV.comp (hc.mono (Icc_subset_Icc hp.1 le_rfl)) hb).congr (fun _ h => h₂ _ h.1)
    rw [← Icc_union_Icc_eq_Icc hp.1 hn]
    exact H₁.union_of_isClosed H₂ isClosed_Icc isClosed_Icc
  · intro s h
    obtain ⟨hz,hz'⟩ := H s ⟨h.1,by linarith [h.2]⟩
    obtain ⟨hw,hw'⟩ := H (s+1) ⟨by linarith [h.1],by linarith [h.2]⟩
    exact he _ hz _ hw (by rw [hz',hw',hr s h])
  intro s h
  rw [h₂ _ (hp.2.trans h.1)]
  exact ht s h

end LeanLibrary.RayClock
