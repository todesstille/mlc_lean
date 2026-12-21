module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Reduction
public import LeanLibrary.ComplexDynamics.ClosedComponents.Cyclic
public import LeanLibrary.ComplexDynamics.ClosedComponents.Shift
public import LeanLibrary.ComplexDynamics.ClosedComponents.Circle
public import LeanLibrary.ComplexDynamics.ClosedComponents.Disk
public import LeanLibrary.ComplexDynamics.ClosedComponents.Homeomorphism
public import LeanLibrary.ComplexDynamics.ClosedComponents.Limit
public import LeanLibrary.ComplexDynamics.ClosedComponents.Exclusion
public import LeanLibrary.ComplexDynamics.ClosedComponents.Interior
public import LeanLibrary.ComplexDynamics.ClosedComponents.Boundary
public import LeanLibrary.ComplexDynamics.ClosedComponents.Neighborhood

public section
noncomputable section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

variable {p q : ℕ} {b c l z w : ℂ} {F : ℂ → ℂ}

theorem same_neutral_orbit (h : NeutralReturn p c z) (k : NeutralReturn q c w) :
    ∃ j < q, z = (quadraticMap c)^[j] w := by
  obtain ⟨hp, _, hz⟩ := neutral_minimal h
  obtain ⟨hq, hle, hw⟩ := neutral_minimal k
  obtain ⟨j,hj,he⟩ := neutral_orbit (c := c) (a := z) (b := w) hp hq rfl rfl hz hw
  exact ⟨j, hj.trans_le hle, he⟩

theorem same_minimal (h : NeutralReturn p c z) (k : NeutralReturn q c w) :
    minimalPeriod (quadraticMap c) z = minimalPeriod (quadraticMap c) w := by
  obtain ⟨j,_,rfl⟩ := same_neutral_orbit h k
  exact cyclic_period k.pos k.fixed j

theorem same_return_value (h : NeutralReturn p c z) (k : NeutralReturn p c w) :
    value p (c,z) = value p (c,w) := by
  obtain ⟨j,_,rfl⟩ := same_neutral_orbit h k
  exact cyclic_value k.fixed j

theorem circle_inj (hp : 0 < p) (h : Extends p b F) : InjOn F (sphere 0 1) :=
  injective_circle hp h (fun a b => same_return_value a b)

theorem closed_inj (hp : 0 < p) (h : Extends p b F) : InjOn F closedDisk :=
  injective_closed h (circle_inj hp h)

theorem disk_homeomorphism (hp : 0 < p) (h : Extends p b F) :
    ∃ e : closedDisk ≃ₜ closure (region p b), ∀ x : closedDisk, (e x : ℂ) = F x :=
  compact_homeomorph (isCompact_closedBall _ _) h.analytic.continuousOn (closed_inj hp h) h.image

theorem circle_homeomorphism (hp : 0 < p) (h : Extends p b F) :
    ∃ e : (sphere (0 : ℂ) 1) ≃ₜ frontier (region p b),
      ∀ x : sphere (0 : ℂ) 1, (e x : ℂ) = F x :=
  compact_homeomorph (isCompact_sphere _ _)
    (h.analytic.continuousOn.mono sphere_subset_closedBall) (circle_inj hp h) h.circle

theorem neutral_outside (hp : 0 < p) (hl : ‖l‖ = 1) (he : Realizes p c l) : c ∉ locus p := by
  obtain ⟨z,hz,hv⟩ := he
  obtain ⟨g,hg,_⟩ := exact_branch hp hz hv hl
  exact branch_outside hp hl hg (fun _ hc ht => disk_limit hl hc ht)

theorem parameter_eq (hp : 0 < p) (h : Extends p b F)
    (hc : c ∈ closure (region p b)) (hl : l ∈ closedDisk) (he : Realizes p c l) :
    F l = c := by
  have hn : ‖l‖ ≤ 1 := by simpa [closedDisk] using hl
  rcases hn.eq_or_lt with hu | hu
  · exact boundary_parameter hp h hc hu he (neutral_outside hp hu he)
      (fun a b => same_return_value a b)
  · exact interior_parameter hp h hc hu he

/-- At multiplier one an exact p-cycle may be absent. -/
theorem unique_parameter (hp : 0 < p) (hb : b ∈ locus p) (hl : l ∈ closedDisk) (hn : l ≠ 1) :
    ∃! c, c ∈ closure (region p b) ∧ Realizes p c l := by
  obtain ⟨F,h⟩ := extension hp hb
  refine ⟨F l, ⟨?_, (regular_except_one h hl hn).2⟩, ?_⟩
  · rw [← h.image]
    exact ⟨l,hl,rfl⟩
  · exact fun _ hc => (parameter_eq hp h hc.1 hl hc.2).symm

end LeanLibrary.ClosedComponents
