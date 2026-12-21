module

public import LeanLibrary.ComplexDynamics.FlightSelection.Chain

/-! FlightSelection — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightSelection

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.MovingPhase LeanLibrary.TurnQuotient
variable {s z e : ℂ} {a b t : ℝ} {J : Set ℝ} {F : ℝ → ℂ → ℂ}

variable {G : ℕ → ℝ → ℂ → ℂ} {N : ℕ}

theorem Chain.size (h : Chain D N J a b G) (he : e = 1 ∨ e = -1)
    (hz : z ∈ family D e N J G) : ‖z‖ < (N:ℝ)⁻¹ := by
  obtain ⟨k,hk,t,ht,rfl⟩ := mem_family.mp hz
  have hh := h.estimates k hk
  exact (rate he hh.pos (hh.read ht).1 (h.start.trans_le hk)).trans_le
    (inv_anti₀ (by exact_mod_cast h.start) (by exact_mod_cast hk))

theorem Chain.accumulates (h : Chain D N J a b G) (he : e = 1 ∨ e = -1) :
    0 ∈ closure (family D e N J G) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.eventually
      (gt_mem_nhds hε))).exists
  have hh := h.estimates k hk
  refine ⟨_,mem_family.mpr ⟨k,hk,a,h.first,rfl⟩,?_⟩
  rw [dist_zero_left]
  exact (rate he hh.pos (hh.read h.first).1 (h.start.trans_le hk)).trans hk'

theorem separate {H : ℕ → ℝ → ℂ → ℂ}
    (h : Chain D N J a b G) (g : Chain D N J a b H) :
    Disjoint (family D 1 N J G) (family D (-1) N J H) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨k,hk,t,ht,rfl⟩ := mem_family.mp hz
  obtain ⟨i,hi,r,hr,he⟩ := mem_family.mp hw
  have hh := h.estimates k hk
  have hg := g.estimates i hi
  have hl : 0 < (sol D 1 G k t).re := (orientation hh.pos (hh.read ht).1 k).1
  rw [← he] at hl
  exact hl.not_ge (orientation hg.pos (hg.read hr).1 i).2.le

end LeanLibrary.FlightSelection
