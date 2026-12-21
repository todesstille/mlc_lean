module

public import LeanLibrary.ComplexDynamics.PetalSaturation.Result

/-! A single moving inverse for all reciprocal times and both return maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CoherentPanel

open Complex Function Set Filter Metric Topology
open LeanLibrary.CommonPetal LeanLibrary.FamilyReturn LeanLibrary.NormalizedTransit
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorAtlas
open LeanLibrary.MarkedAtlas LeanLibrary.OrbitComparison LeanLibrary.LiftPassage
open LeanLibrary.MarkedCut LeanLibrary.PetalSaturation

variable {d : Profile} {l N m : ℕ} {a s t v u w : ℂ} {B μ C δ : ℝ}
variable {h Z U W φ ψ : ℂ → ℂ} {S V : Set ℂ}
variable {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}

/-- The input label is fixed. The sign of the outgoing cylinder, the
integer return clock, and the choice of physical source can all vary. -/
theorem inverse_eq (b : Scheme d l μ C δ) (hf : Based h S)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re)
    (x : Prepared d h S a s l B N t Z U φ)
    (y : Prepared d h V a u l B m v Z W ψ) :
    EqOn U W (band (B+1)) := by
  obtain ⟨ht,_⟩ := b.supply h S hf a ha hn hr
  have pq := b.setup.start hf.base (ball_subset_ball b.small ha)
    ⟨hn,hr.trans (le_abs_self _)⟩ ht
  have he := same_mark pq x.produced.1 y.produced.1
  subst v
  intro w hw
  refine recognize x.transport.base x.transport.model x.transport.angle hw.1
    (follows (x.transport.tracks _ hw) le_rfl) (follows (y.transport.tracks _ hw) le_rfl) ?_
  rw [x.transport.image w hw,y.transport.image w hw,
    LiftPassage.projected,LiftPassage.projected,comp_apply,comp_apply]
  rcases le_total N m with hN|hm
  · rw [same_lift pq hN (x.transport.inside w hw)]
  rw [same_lift pq hm (y.transport.inside w hw)]

end LeanLibrary.CoherentPanel
