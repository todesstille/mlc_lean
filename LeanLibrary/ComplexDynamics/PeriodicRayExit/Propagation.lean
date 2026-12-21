module

public import LeanLibrary.ComplexDynamics.ZeroRayBarrier.Result

/-! Part I §4. Exit from the lower half-plane by backward propagation of signs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicRayExit

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

open LeanLibrary.QuadrantDisks

variable {b t : ℝ} {u v f : ℂ}

open LeanLibrary.BackwardProgress

variable {Z : ℕ → ℂ} {n i : ℕ} {x y : ℝ}

open LeanLibrary.BackwardTurns

open LeanLibrary.DynamicalRays LeanLibrary.ZeroRayLanding LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants
variable {G : ℂ → ℂ} {s X : ℝ}

open LeanLibrary.ZeroRayTurns

open LeanLibrary.ExternalUniformization
variable {F : ℝ → ℂ}
open LeanLibrary.ExternalEscape

open LeanLibrary.ContinuousZeroTurns

open LeanLibrary.DiskRadical LeanLibrary.SchlichtDiskBounds
variable {r : ℝ} {d : ℕ} {P : ℂ → ℂ}

open LeanLibrary.SlowExternalDisk

variable {A B : ℝ → ℂ} {S : Set ℝ}

open LeanLibrary.SlowExternalArc

variable {W Y : ℝ}

open LeanLibrary.ZeroRayBarrier

variable {p : ℕ} {c : ℂ}

/-- The preimage of a lower arc which starts below the real line
cannot change the sign of its imaginary part. -/
theorem one (hc : 0 < c.im) (hS : IsPreconnected S)
    (hF : ContinuousOn F S) (hx : x ∈ S) (h₀ : (F x).im < 0)
    (hh : ∀ s ∈ S, (quadraticMap c (F s)).im < 0) :
    ∀ s ∈ S, (F s).im < 0 := by
  intro s hs
  by_contra! h
  obtain ⟨y,hy,he⟩ := hS.intermediate_value hx hs (continuous_im.comp_continuousOn hF)
    (show (0:ℝ) ∈ Icc (F x).im (F s).im from ⟨h₀.le,h⟩)
  change (F y).im = 0 at he
  have hi := hh _ hy
  simp only [quadraticMap,add_im,pow_two,mul_im,he] at hi
  linarith

theorem pull (hc : 0 < c.im) (hS : IsPreconnected S)
    (hF : ContinuousOn F S) (hx : x ∈ S)
    (h₀ : ∀ i < p, ((quadraticMap c)^[i] (F x)).im < 0)
    (hh : ∀ s ∈ S, ((quadraticMap c)^[p] (F s)).im < 0) :
    ∀ s ∈ S, (F s).im < 0 := by
  have hi : ∀ j ≤ p, ∀ s ∈ S, ((quadraticMap c)^[j] (F s)).im < 0 := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hh
    | of_succ j hj ih =>
      have hm : Continuous (quadraticMap c) := by unfold quadraticMap; fun_prop
      refine one hc hS ((hm.iterate j).comp_continuousOn hF) hx (h₀ _ hj) ?_
      intro s hs
      have hh' := ih s hs
      rw [iterate_succ_apply'] at hh'
      exact hh'
  exact hi 0 (Nat.zero_le _)

theorem propagate (hc : 0 < c.im) (hF : ContinuousOn F (Ioi 0)) (hr : 1 < R)
    (he : ∀ s > 0, (quadraticMap c)^[p] (F s) = F (R*s)) (hx : 0 < x)
    (h₀ : ∀ i < p, ((quadraticMap c)^[i] (F x)).im < 0)
    (hh : ∀ s ∈ Icc x (R*x), (F s).im < 0) (m : ℕ) :
    ∀ s ∈ Icc (x/R^m) (R*x), (F s).im < 0 := by
  have hp := zero_lt_one.trans hr
  have hy : x ≤ R*x := le_mul_of_one_le_left hx.le hr.le
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    have hn : x/R^(m+1) ≤ x := div_le_self hx.le (one_le_pow₀ hr.le)
    intro s hs
    rcases le_total x s with h|h
    · exact hh s ⟨h,hs.2⟩
    have hg : Icc (x/R^(m+1)) x ⊆ Ioi (0:ℝ) :=
      fun z hz => lt_of_lt_of_le (by positivity) hz.1
    refine pull hc isPreconnected_Icc (hF.mono hg) (right_mem_Icc.mpr hn) h₀ ?_ s ⟨hs.1,h⟩
    intro z hz
    rw [he z (hg hz)]
    apply ih
    refine ⟨?_,mul_le_mul_of_nonneg_left hz.2 hp.le⟩
    rw [pow_succ,← div_div] at hz
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hz.1

end LeanLibrary.PeriodicRayExit
