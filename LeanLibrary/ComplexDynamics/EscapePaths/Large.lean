module

public import LeanLibrary.ComplexDynamics.EscapePaths.Cusp

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

/-- The lower-end convention in the escape construction. -/
def target (z : ℂ) := turn (-z)

theorem target_norm (z : ℂ) : ‖target z‖ = Real.exp (2*Real.pi*z.im) := by
  rw [target,turn_norm,neg_im,neg_mul_neg]

theorem target_analytic (z : ℂ) : AnalyticAt ℂ target z :=
  (analyticAt_const.mul analyticAt_id.neg).cexp

theorem large_target : Tendsto (fun z => ‖target z‖) atHeight atTop := by
  simp only [target_norm]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_comap.const_mul_atTop (by positivity : 0 < 2*Real.pi))

theorem Sheet.threshold (s : Sheet F D) : ∃ r : ℝ, ∀ z ∈ high r, target z ∉ D := by
  obtain ⟨M,hM⟩ := s.bd.exists_norm_le
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (eventually_comap.mp (large_target.eventually (eventually_gt_atTop M)))
  exact ⟨r,fun z hz h => not_lt_of_ge (hM _ h) (hr _ (le_of_lt hz) z rfl)⟩

/-- A solution of length k+1 above a half-plane of large target values. -/
structure Branch (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (g : ℂ → ℂ) (r : ℝ) : Prop where
  outside : ∀ z ∈ high r, target z ∉ D
  hol : AnalyticOnNhd ℂ g (high r)
  sol : ∀ z ∈ high r, g z ∈ Fiber F D (target z) (k+1)

theorem Sheet.branch (s : Sheet F D) (d : DisksAt F D 1)
    (ht : ∀ z ∈ high r, target z ∉ D) (hu : u ∈ high r)
    (hv : v ∈ Fiber F D (target u) (k+1)) :
    ∃ g, Branch F D k g r ∧ g u = v := by
  obtain ⟨g,hg,h0,he⟩ := s.solve d (high_open r) (high_convex r)
    (fun z _ => target_analytic z) ht hu hv
  exact ⟨g,⟨ht,hg,he⟩,h0⟩

theorem Branch.exit (h : Branch F D k g r) (hu : u ∈ high r) :
    Exit F D (k+1) (g u) := ⟨(h.sol u hu).1,by rw [(h.sol u hu).2]; exact h.outside _ hu⟩

theorem Branch.nonperiodic (h : Branch F D k g r) (s : Sheet F D) (hd : NoPuncture D)
    (ht : 0 < τ) (hp : ∀ z ∈ high r, g (z+τ) = g z) : False := by
  let : (atHeight).NeBot := height_neBot
  obtain ⟨a,_,ha⟩ := periodic_limit hd s.bd ht h.hol
    (fun _ hz => (h.exit hz).before 0 (Nat.zero_lt_succ k)) hp
  obtain ⟨b,hb,hb'⟩ := periodic_limit (g := mark F k ∘ g) hd s.bd ht
    (fun z hz => (s.analytic (h.exit hz).before (Nat.le_succ k)).comp (h.hol z hz))
    (fun _ hz => (h.exit hz).before k (Nat.lt_succ_self _))
    (fun z hz => congrArg (mark F k) (hp z hz))
  have hl : Tendsto target atHeight (𝓝 (a * F b)) := by
    refine (ha.mul ((s.hol _ hb).continuousAt.tendsto.comp hb')).congr' ?_
    exact (above r).mono fun z hz => (h.sol z hz).2
  obtain ⟨z,hz,hz'⟩ := ((hl.norm.eventually (gt_mem_nhds (lt_add_one _))).and
    (large_target.eventually (eventually_gt_atTop (‖a * F b‖+1)))).exists
  exact lt_asymm hz hz'

end LeanLibrary.EscapePaths
