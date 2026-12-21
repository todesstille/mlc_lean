module

public import LeanLibrary.ComplexDynamics.StripSeed.Boundary

/-! Analytic seed on the entire marked half-strip and its finite pullbacks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StripSeed

open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}
variable (d : Incoming f S Z G U B) (b : Family f S criticalValue G M T)

include d in
theorem bounded_preimage (hk : IsCompact K) (hi : K ⊆ Z '' target) :
    ∃ r : ℝ, ∀ w ∈ target, Z w ∈ K → ‖w‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hx,ht⟩ := hk.exists_isMinOn h continuous_norm.continuousOn
  have hn : 0 < ‖x‖ := by
    obtain ⟨w,hw,he⟩ := hi hx
    rw [← he]
    exact norm_pos_iff.mpr (d.model.small _ hw).1
  refine ⟨(8/3)/‖x‖,?_⟩
  intro w hw he
  rw [le_div_iff₀ hn]
  linarith [(d.model.ends _ hw).2,mul_le_mul_of_nonneg_left (show ‖x‖ ≤ ‖Z w‖ from ht he)
    (norm_nonneg w),norm_nonneg (Z w)]

include d b in
theorem marked_seed : Seed f S criticalValue G (Z '' target) (seed f Z M U) where
  subset := by rintro _ ⟨z,hz,rfl⟩;exact in_source d hz
  marked := ⟨1,LeanLibrary.AttractingSector.one_mem,d.model.marked⟩
  forward := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z+1,by simpa using nat_target hz 1,(d.model.add _ hz).symm⟩
  regular := by rintro _ ⟨z,hz,rfl⟩;exact regular_on d hz
  changes := by rintro _ ⟨z,hz,rfl⟩;exact (seed_lift d b hz).1
  fixes := marked d b
  abel := by
    intro K hi hk
    obtain ⟨r,hr⟩ := bounded_preimage d hk hi
    have hc := (isCompact_closedBall (0:ℂ) (r+1)).inter_left closed_target
    filter_upwards [agrees d b hc inter_subset_left,d.abel,d.grows.eventually
      (eventually_ge_atTop (r+1))] with n he hn ht x hx
    obtain ⟨w,hw,rfl⟩ := hi hx
    have hm := hr w hw hx
    have hu : w+1 ∈ target := by simpa using nat_target hw 1
    have hv : ‖w+1‖ ≤ r+1 := by linarith [norm_add_le w (1:ℂ),norm_one (α := ℂ)]
    rw [d.model.add _ hw,he w ⟨hw,mem_closedBall_zero_iff.mpr (by linarith)⟩,
      he (w+1) ⟨hu,mem_closedBall_zero_iff.mpr hv⟩]
    exact hn w ⟨hw,by linarith [Complex.re_le_norm w]⟩ ⟨hu,(Complex.re_le_norm _).trans (hv.trans ht)⟩

include d b in
theorem motion {l : ℕ} (h : Valid f S (Z '' target) K l) :
    let A := step f M (seed f Z M U) l
    (∀ z ∈ SourceMotion.trace f K l, Moves A id z) ∧
    ∀ᶠ n in atTop, Carries f K l (G n) (T n) (A n) (seed f Z M U n) :=
  SourceMotion.motion b (marked_seed d b) h

end LeanLibrary.StripSeed
