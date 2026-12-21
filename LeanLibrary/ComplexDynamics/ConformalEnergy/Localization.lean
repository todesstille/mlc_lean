module

public import LeanLibrary.ComplexDynamics.DiskTrace.Result
public import LeanLibrary.ComplexDynamics.ConformalPullback.Result
public import LeanLibrary.ComplexDynamics.Beltrami.Result
public import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-! Conformal invariance for compactly supported real Dirichlet functions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConformalEnergy

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
open LeanLibrary.ConformalPullback LeanLibrary.Beltrami
variable {f : ℂ → ℂ} {Δ Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

open LeanLibrary.DiskTrace

/-- Zero extension is smooth even for extremely irregular source boundaries. -/
theorem localization (h : ConformalOn f Ω Δ) (φ : TestFunction Δ ℝ ⊤) :
    let a := (Ω : Set ℂ).indicator (φ ∘ f)
    ContDiff ℝ (↑(⊤ : ℕ∞)) a ∧ HasCompactSupport a ∧ tsupport a ⊆ (Ω : Set ℂ) := by
  intro a
  let K := pullDomain f Ω (tsupport φ)
  have hc : IsCompact K := compact_lift h φ.hasCompactSupport φ.tsupport_subset
  have hs : support a ⊆ K := by
    intro z hz
    by_cases hz' : z ∈ (Ω : Set ℂ)
    · refine ⟨hz',show f z ∈ closure (support φ) from subset_closure ?_⟩
      simpa only [a,mem_support,indicator_of_mem hz',comp_apply] using hz
    simp [mem_support,a,hz'] at hz
  have ht : tsupport a ⊆ K := closure_minimal hs hc.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport _) ht,
    fun z hz => (ht hz).1⟩
  intro z
  by_cases hz : z ∈ (Ω : Set ℂ)
  · apply (φ.contDiff.contDiffAt.comp z
      ((h.analytic z hz).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [h.source.mem_nhds hz] with y hy using indicator_of_mem hy _
  apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
  have he : z ∈ Kᶜ := fun h' => hz h'.1
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds he] with y hy
  exact not_ne_iff.mp (fun hn => hy (hs hn))

def pull (h : ConformalOn f Ω Δ) (φ : TestFunction Δ ℝ ⊤) : TestFunction Ω ℝ ⊤ :=
  ⟨(Ω : Set ℂ).indicator (φ ∘ f), (localization h φ).1,
    (localization h φ).2.1,(localization h φ).2.2⟩

theorem pull_apply (h : ConformalOn f Ω Δ) (φ : TestFunction Δ ℝ ⊤) (hx : x ∈ Ω) :
    pull h φ x = φ (f x) := indicator_of_mem (show x ∈ (Ω : Set ℂ) from hx) _

theorem pull_sub (h : ConformalOn f Ω Δ) (φ ψ : TestFunction Δ ℝ ⊤) :
    pull h (φ - ψ) = pull h φ - pull h ψ := by
  ext z
  by_cases hz : z ∈ (Ω : Set ℂ)
  · simp [pull_apply h _ hz]
  · simp [pull,hz]

end LeanLibrary.ConformalEnergy
