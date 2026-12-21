module

public import LeanLibrary.ComplexDynamics.RegularPullbacks.Result

/-! From a single hit to a compatible system on the full domain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StabilizedBranches

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

/-- The iterate read from any sufficiently late representative. -/
def Hits (c : ℂ) (p : ℕ) (M : ℂ) (V : ℂ → ℂ) (z : ℂ) (m : ℕ) (y : ℂ) :=
  ∀ᶠ n in atTop, (quadraticMap c)^[m+n*p] (representative M V n z) = y

theorem exp_left (hM : 0 < M.re) (z : ℂ) :
    Tendsto (fun n : ℕ => Complex.exp (z-n*M)) atTop (𝓝 0) := by
  apply tendsto_def.mpr
  intro s hs
  obtain ⟨r,hr⟩ := far_left ((eventually_mem_set.mpr hs).filter_mono nhdsWithin_le_nhds)
  exact (retreat_more hM z r).mono fun n hn => hr _ hn

theorem returns {f : ℂ → ℂ} (hv : Linear f u a κ V) : f u = u := by
  simpa only [hv.center,mul_zero] using hv.law'.self_of_nhds

theorem multiplier {f : ℂ → ℂ} (hv : Linear f u a κ V) (hf : Differentiable ℂ f) :
    deriv f u = a := by
  have he : f ∘ V =ᶠ[𝓝 0] fun z => V (a*z) := hv.law'
  have h := (hf (V 0)).hasDerivAt.comp (0 : ℂ) hv.normal
  have h' := hv.normal
  rw [← mul_zero a] at h'
  have hh := h'.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul a)
  simpa only [hv.center,mul_one,one_mul] using (h.congr_of_eventuallyEq he.symm).unique hh

structure System (c : ℂ) (p : ℕ) (U : Set ℂ) (Y : ℂ → ℂ) (m : ℕ)
    (F : ℕ → ℂ → ℂ) : Prop where
  branches : ∀ᶠ n in atTop, Branch c U Y (m+n*p) (F n)
  commute : ∀ᶠ n in atTop, ∀ w ∈ U, (quadraticMap c)^[p] (F (n+1) w) = F n w

theorem system_of_hit (g : Target c U Y) (hx : x ∈ U)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hz : Hits c p M V z m (Y x)) :
    ∃ F, System c p U Y m F ∧ ∀ᶠ n in atTop, F n x = representative M V n z := by
  classical
  have hp : ∀ n : ℕ, ∃ B, (quadraticMap c)^[m+n*p] (representative M V n z) = Y x →
      Branch c U Y (m+n*p) B ∧ B x = representative M V n z := by
    intro n
    by_cases h : (quadraticMap c)^[m+n*p] (representative M V n z) = Y x
    · obtain ⟨B,hB⟩ := g.pullback hx h
      exact ⟨B,fun _ => hB⟩
    · exact ⟨id,fun he => (h he).elim⟩
  choose F hF using hp
  have hb := Filter.Eventually.mono hz hF
  refine ⟨F,⟨hb.mono fun _ h => h.1,?_⟩,hb.mono fun _ h => h.2⟩
  obtain ⟨r,hr⟩ := back_step hv hm
  filter_upwards [hb,(tendsto_add_atTop_nat 1).eventually hb,
    retreat_more (log_positive hm hv.expands) z r] with n hn hn' hd
  apply compatible g hn.1 _ hx
  · rw [hn'.2,hn.2,hr z n hd]
  · simpa only [Nat.succ_mul,← add_assoc] using hn'.1

end LeanLibrary.StabilizedBranches
