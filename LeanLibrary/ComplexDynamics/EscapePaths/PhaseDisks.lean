module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhasePath

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

def disks (b : J → ℂ) (r : ℝ) : Set ℂ := ⋃ t, closedBall (b t) (2*r)

theorem disks_compact (hb : Continuous b) (r : ℝ) : IsCompact (disks b r) := by
  let f (z : J × ℂ) := b z.1 + z.2
  have hc : Continuous f := (hb.comp continuous_fst).add continuous_snd
  have he : disks b r = f '' (univ ×ˢ closedBall (0:ℂ) (2*r)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht⟩ := mem_iUnion.mp hz
      exact ⟨(t,z-b t),⟨mem_univ _,by simpa [mem_closedBall,dist_eq_norm] using ht⟩,
        by simp [f]⟩
    · rintro ⟨⟨t,w⟩,⟨_,hw⟩,rfl⟩
      exact mem_iUnion.mpr ⟨t,by simpa [f,mem_closedBall,dist_eq_norm] using hw⟩
  rw [he]
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).image hc

def PhaseDisks (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (b : J → ℂ) (r δ : ℝ) :=
  Window (phaseMark F k) (phaseDomain F D k) (range b) r δ

theorem MarkedPath.windows (h : MarkedPath F D k b q) (s : Sheet F D) (he : 0 < ε) :
    ∃ r δ, r < ε ∧ PhaseDisks F D k b r δ := by
  refine MovingPhase.windows (s.phase_open k) (s.phase_analytic k) (isCompact_range h.cont)
    (range_subset_iff.mpr fun t => (h.fiber t).1) ?_ he
  rintro _ ⟨t,rfl⟩
  exact h.nonzero s t

theorem PhaseDisks.active (h : PhaseDisks F D k b r δ) :
    disks b r ⊆ phaseDomain F D k := by
  intro z hz
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  exact h.fits _ (mem_range_self t) ht

theorem PhaseDisks.solve (h : PhaseDisks F D k b r δ) (a : MarkedPath F D k b q)
    (hg : AnalyticOnNhd ℂ g (disks b r))
    (ht : ∀ t, AnalyticOnNhd ℂ (T t) (closedBall (b t) (2*r)))
    (hc : ContinuousOn (uncurry T) (tubePath b r))
    (he : ∀ z ∈ disks b r, ‖g z - phaseMark F k z‖ ≤ δ*r/8)
    (hy : ∀ t, ∀ z ∈ closedBall (b t) (2*r), ‖T t z - q t‖ ≤ δ*r/8) :
    ∃ f, Route (fun t z => g z - T t z) b r f := by
  have hm (t : J) : closedBall (b t) (2*r) ⊆ disks b r := fun _ hz => mem_iUnion.mpr ⟨t,hz⟩
  have hu : MapsTo Prod.snd (tubePath b r) (disks b r) :=
    fun p hp => hm p.1 (closedBall_subset_closedBall (by linarith [h.pos]) hp)
  refine route h a.cont (fun t => mem_range_self t)
    (fun t z hz => (hg z (hm t hz)).fun_sub (ht t z hz))
    ((hg.continuousOn.comp continuousOn_snd hu).sub hc) ?_
  intro t z hz
  have hh : phaseMark F k (b t) = q t := (a.fiber t).2
  rw [hh,show g z - T t z - (phaseMark F k z - q t) =
       (g z - phaseMark F k z) - (T t z - q t) by abel]
  exact (norm_sub_le _ _).trans (by linarith [he _ (hm t hz),hy t z hz])

end LeanLibrary.EscapePaths
