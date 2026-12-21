module

public import LeanLibrary.ComplexDynamics.ParentLogExpansion.Result

/-! Parts I and II. Entering a small chart by connectedness and analytic continuation. -/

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

/-- A continuation principle with a moving size test. Only regularity
where the non-strict test holds is required for the identity. -/
theorem continuation {X : Set ℂ} {m : ℂ → ℝ} {a : ℂ} {t : ℝ}
    (hc : IsPreconnected X) (hm : ∀ c ∈ X, ContinuousAt m c)
    (hf : ∀ c ∈ X, m c ≤ t → AnalyticAt ℂ f c)
    (hg : ∀ c ∈ X, m c ≤ t → AnalyticAt ℂ g c)
    (ha : a ∈ X) (ht : m a < t) (he : f =ᶠ[𝓝 a] g)
    (avoid : ∀ c ∈ X, m c = t → f c ≠ g c) :
    ∀ c ∈ X, m c < t ∧ f =ᶠ[𝓝 c] g := by
  let U := {c : ℂ | ∀ᶠ z in 𝓝 c, m z < t ∧ f z = g z}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h => Filter.Eventually.eventually_nhds h
  have ha' : a ∈ U := ((hm a ha).eventually (gt_mem_nhds ht)).and he
  have hu : closure U ∩ X ⊆ U := by
    rintro c ⟨hl,hx⟩
    by_cases h : c ∈ U
    · exact h
    have hh := mem_closure_iff_frequently.mp hl
    have hs : m c ≤ t := by
      by_contra! hgt
      obtain ⟨x,hu,hx'⟩ := (hh.and_eventually ((hm c hx).eventually (lt_mem_nhds hgt))).exists
      exact (Filter.Eventually.self_of_nhds hu).1.not_gt hx'
    have hv : f =ᶠ[𝓝 c] g := by
      apply ((hf c hx hs).frequently_eq_iff_eventually_eq (hg c hx hs)).mp
      rw [frequently_nhdsWithin_iff]
      exact hh.mono fun x hu => ⟨(Filter.Eventually.self_of_nhds hu).2,
        fun heq => h ((show x = c from heq) ▸ hu)⟩
    have hw : m c < t := hs.lt_of_ne (fun heq => avoid c hx heq hv.eq_of_nhds)
    exact ((hm c hx).eventually (gt_mem_nhds hw)).and hv
  intro c hx
  have hh : ∀ᶠ z in 𝓝 c, m z < t ∧ f z = g z :=
    hc.subset_of_closure_inter_subset ho ⟨a,ha,ha'⟩ hu hx
  exact ⟨hh.self_of_nhds.1, hh.mono fun _ h => h.2⟩

end LeanLibrary.MarkContinuation
