module

public import LeanLibrary.ComplexDynamics.MovingFlightMarks.Analytic

/-! MovingFlightMarks — Glue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFlightMarks

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

open LeanLibrary.ReciprocalFlight LeanLibrary.FlightSelection
variable {F : ℂ → ℂ → ℂ} {X : ℂ → ℂ} {Y : ℂ → ℝ → ℂ}
variable {ρ t l r : ℝ} {e : ℂ} {J : Set ℝ} {N : ℕ}

structure Start (B K D ρ : ℝ) (N : ℕ) : Prop where
  level : Level B K D
  large : 8 ≤ D
  pos : 0 < N
  small : (N:ℝ)⁻¹ < ρ
  time : ∀ k ≥ N, Long B D k

theorem starts (b : Level B K D) (hd : 8 ≤ D) (hρ : 0 < ρ) :
    ∀ᶠ N in atTop, Start B K D ρ N := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (long_time B D)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually (gt_mem_nhds hρ))]
    with N hn hn' hr using ⟨b,hd,hn',hr,fun i hi => hk _ (hn.trans hi)⟩

theorem Start.offset (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hk : N ≤ k) (hs : s ∈ disc D) : detune e k s ∈ ball (0:ℂ) ρ := by
  rw [mem_ball_zero_iff]
  exact ((rate he (by linarith [b.large]) hs (b.pos.trans_le hk)).trans_le
    (inv_anti₀ (by exact_mod_cast b.pos) (by exact_mod_cast hk))).trans b.small

theorem Marks.passage (h : Marks K D ρ J l r F X Y) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D) (ht : t ∈ J) :
    (∀ i ≤ k, atTime F X i (detune e k s) ≠ 0 ∧ ‖atTime F X i (detune e k s)‖ < radius) ∧
    ‖equation F X Y e k t s - (s+2*D)‖ ≤ D/1024 := by
  have ha := b.offset he hk hs
  have hw := (b.time k hk).window b.level he (disc_iff.mp hs)
  exact shoot b.level (b.time k hk) hw (h.base _ ha) (h.x _ ha) (h.y _ ha t ht)

theorem Marks.chain (h : Marks K D ρ J l r F X Y) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) : Chain D N J l r (equation F X Y e) := by
  refine ⟨b.large,b.pos,h.connected,h.lo,h.hi,?_,?_⟩
  · intro k hk
    have hd : 0 < D := by linarith [b.large]
    refine ⟨hd,?_,fun s hs => h.endpoint b.level (b.offset he hk hs) k,
      fun t ht s hs => (h.passage b he hk hs ht).2⟩
    intro t ht s hs
    exact (h.analytic b.level (b.offset he hk hs) ht (h.passage b he hk hs ht).1).comp
      (FlightSelection.regular hd hs k e)
  intro k hk s hs _ hz
  have ha := b.offset he hk hs
  unfold equation mismatch at hz ⊢
  rw [glue_offset,hit (h.base _ ha),iterate_succ_apply', (hit (h.base _ ha)).mp hz]
  exact h.step _ ha

end LeanLibrary.MovingFlightMarks
