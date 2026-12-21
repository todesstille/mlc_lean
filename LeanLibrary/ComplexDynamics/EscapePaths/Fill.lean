module

public import LeanLibrary.ComplexDynamics.EscapePaths.Period

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open Function.Periodic

theorem q_preimage (ht : 0 < τ) (hu : u ∈ ball (0:ℂ) 1) (hn : u ≠ 0) :
    ∃ z ∈ high 0, qParam τ z = u := by
  have he := qParam_right_inv ht.ne' hn
  refine ⟨_,?_,he⟩
  apply (norm_qParam_lt_iff ht 0 _).mp
  simpa [he] using mem_ball_zero_iff.mp hu

theorem q_small (ht : 0 < τ) (hu : u ∈ high 0) : qParam τ u ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr (norm_qParam_lt_one ht hu)

theorem Around.fill (h : Around F D g) (s : Sheet F D) (hc : CriticalEnd F D) (ht : 0 < τ)
    (hp : Periodic (up g) (τ:ℂ)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) D ∧
      F (G 0) = 1 ∧ ∀ z ∈ high 0, G (qParam τ z) = g z := by
  let : (atHeight).NeBot := height_neBot
  obtain ⟨a,ha,hl⟩ := hc g h.hol h.inside h.right
  let G := cuspFunction τ (up g)
  have he (z : ℂ) (hz : z ∈ high 0) : G (qParam τ z) = g z :=
    (eq_cuspFunction ht.ne' hp z).trans (up_val hz)
  have hh : Tendsto (up g) atHeight (𝓝 a) :=
    hl.congr' ((above 0).mono fun _ hz => (up_val hz).symm)
  have h0 : G 0 = a := by
    unfold G
    rw [cuspFunction,update_self]
    exact (hh.comp (invQParam_tendsto ht)).limUnder_eq
  have hm : MapsTo G (ball 0 1) D := by
    intro w hw
    by_cases hn : w = 0
    · rw [hn,h0]; exact ha
    obtain ⟨z,hz,rfl⟩ := q_preimage ht hw hn
    rw [he z hz]
    exact h.inside hz
  have hg : AnalyticOnNhd ℂ G (ball 0 1) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds _ one_pos)).mp
    constructor
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := q_preimage ht hw.1 hw.2
      exact (differentiableAt_cuspFunction ht.ne' hp
        ((h.hol z hz).differentiableAt.congr_of_eventuallyEq (up_near hz))).differentiableWithinAt
    · rw [show G = update (up g ∘ invQParam τ) 0 a from by
          unfold G cuspFunction; rw [(hh.comp (invQParam_tendsto ht)).limUnder_eq]]
      exact continuousAt_update_same.mpr (hh.comp (invQParam_tendsto ht))
  refine ⟨G,hg,hm,?_,he⟩
  rw [h0]
  exact tendsto_nhds_unique ((s.hol a ha).continuousAt.tendsto.comp hl)
    (one_plus_limit.congr' ((above 0).mono fun z hz => (h.right z hz).symm))

theorem q_one (z : ℂ) : qParam 1 z = turn z := by simp [qParam,turn,kappa]

theorem q_sq (z : ℂ) : qParam 2 z ^ 2 = turn z := by
  rw [qParam,turn,kappa,sq,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem q_flip (z : ℂ) : qParam 2 (z+1) = -qParam 2 z := by
  rw [qParam,qParam,show 2 * (Real.pi : ℂ) * I * (z+1) / ((2:ℝ):ℂ) =
    2 * (Real.pi : ℂ) * I * z / ((2:ℝ):ℂ) + Real.pi * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I,mul_neg_one]

end LeanLibrary.EscapePaths
