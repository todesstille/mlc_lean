module

public import LeanLibrary.ComplexDynamics.Beltrami.Continuity
public import LeanLibrary.ComplexDynamics.Beltrami.Jacobian
public import LeanLibrary.ComplexDynamics.Beltrami.Orientation
public import LeanLibrary.ComplexDynamics.HybridRigidity.Uniqueness

/-!
# The principal measurable Riemann mapping theorem on the plane

For essentially compactly supported coefficients of arbitrary essential
bound k < 1, see `measurable_riemann_mapping`, `solution_unique`,
`unique_principal` and `two_sided`. The latter keeps one exponent and one
operator estimate for both directions and gives the inverse coefficient almost everywhere.

`Solution.hybrid` supplies all analytic and orientation hypotheses of
hybrid rigidity from a principal solution conformal on the marked set.
The dynamical chart equations must still be established by the surgery.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped ComplexConjugate
open HybridRigidity
variable {H : ℂ ≃ₜ ℂ} {ν : ℂ → ℂ}

/-- Estimates for the two directions with a common constant. -/
structure Estimates (p : ℝ≥0∞) (C k : ℝ≥0) (R : ℝ) (μ F u v : ℂ → ℂ) : Prop
    extends Solution μ p F u v where
  dbar : (eLpNorm v p volume).toReal ≤ (eLpNorm μ p volume).toReal / (1 - ↑(k*C))
  dz : (eLpNorm u p volume).toReal ≤ C * (eLpNorm v p volume).toReal
  decay : ∀ w : ℂ, 2 * R ≤ ‖w‖ → ‖w‖ * ‖F w - w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖v z‖

theorem two_sided (hk : k < 1) :
    ∃ (p : ℝ≥0∞) (C : ℝ≥0), 2 < p ∧ p ≠ ∞ ∧ k*C < 1 ∧
      ∀ {μ : ℂ → ℂ} {R : ℝ}, Data μ k R →
        ∃ (H : ℂ ≃ₜ ℂ) (u v ν a b : ℂ → ℂ) (M : ℝ),
          Estimates p C k R μ H u v ∧ Measurable ν ∧ Data ν k M ∧ (∀ z, ‖ν z‖ ≤ (k:ℝ)) ∧
          support ν ⊆ H '' closedBall 0 R ∧
          (∀ᵐ z ∂volume, ν (H z) = -v z / conj (1 + u z)) ∧
          (∀ᵐ w ∂volume, ‖ν w‖ = ‖μ (H.symm w)‖) ∧ Estimates p C k M ν H.symm a b := by
  obtain ⟨p,_,C,hp,ht,_,_,hn,hs⟩ := measurable_riemann_mapping hk
  refine ⟨p,C,hp,ht,hn,?_⟩
  intro μ R d
  obtain ⟨H,u,v,h,hb,hl,hr⟩ := hs d
  obtain ⟨ν,M,hm,hd,hb',hs',he⟩ := h.transport d
  obtain ⟨G,a,b,g,hb'',hl',hr'⟩ := hs hd
  have hg := h.cancel d hk hp.le g hp.le hm he
  have he' : ∀ᵐ z ∂volume, ν (H z) = -v z / conj (1 + u z) := by
    filter_upwards [he,h.strict d hk hp.le] with z hz ht'
    have hne := norm_pos_iff.mp ((norm_nonneg _).trans_lt ht')
    exact (eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr hne)).mpr hz
  refine ⟨H,u,v,ν,a,b,M,⟨h,hb,hl,hr⟩,hm,hd,hb',hs',he',?_,?_⟩
  · have eq : ∀ᵐ z ∂volume, ‖ν (H z)‖ = ‖μ z‖ := by
      filter_upwards [he',h.equation,h.strict d hk hp.le] with z h1 h2 h3
      rw [h1,h2,norm_div,norm_neg,norm_mul,Complex.norm_conj,
        mul_div_cancel_right₀ _ ((norm_nonneg _).trans_lt h3).ne']
    simpa using (h.both_directions d hk hp.le).2.ae eq
  · rw [← hg]
    exact ⟨g,hb'',hl',hr'⟩

/-- This leaves only the dynamical chart (filled image and local conjugacy)
and vanishing of the coefficient on K to the caller. -/
theorem Solution.hybrid {f : ℂ → ℂ} {K : Set ℂ} {P : Polynomial ℂ}
    (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1) (hp : 2 ≤ p)
    (hd : 2 ≤ P.natDegree) (hc : Chart f K P H.toOpenPartialHomeomorph)
    (hz : ∀ᵐ z ∂volume.restrict K, μ z = 0) :
    HybridStraightening f K P H.toOpenPartialHomeomorph :=
  ⟨hc,fun _ hx => direct_at_of_normalized hx h.continuous H.injective h.infinity,
    h.traceOn hp (hc.compact hd).isBounded hz,
    h.inverse_qcOn d hk hp (Polynomial.isCompact_filledJuliaSet hd).isBounded⟩

/-- Minimal energy input for uniqueness. Only the antiholomorphic derivative
needs a local square integral. Global finite energy of both corrections follows. -/
def Principal (μ F : ℂ → ℂ) : Prop :=
  Continuous F ∧ Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) ∧
  ∃ (u v : ℂ → ℂ), MemLpLoc 2 univ v ∧
    HasWeakFDerivOn volume ⊤ F (fun z => wirtingerPartsCLM (1 + u z) (v z)) ∧
    ∀ᵐ z ∂volume, v z = μ z * (1 + u z)

theorem Principal.solution (h : Principal μ F) (d : Data μ k R) :
    ∃ u v, Solution μ 2 F u v := by
  obtain ⟨hc,ht,u,v,hv,hw,he⟩ := h
  have ho : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0 := by
    filter_upwards [d.outside,he] with z hz he' using fun h' => by rw [he',hz h',zero_mul]
  have hv' : MemLp v 2 volume := by
    apply MemLp.ae_eq (cutoff_ae ho)
    rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
    exact memLpLoc_iff.mp hv _ (subset_univ _) (isCompact_closedBall _ _)
  have ha := (reconstruct hc ht hw hv' ho).2
  exact ⟨u,v,hc,ht,(Lp.memLp _).ae_eq ha.symm,hv',fun _ => hw.mono le_top,he⟩

theorem unique_principal (hk : k < 1) (d : Data μ k R) : ∃! F, Principal μ F := by
  obtain ⟨p,_,_,hp,_,_,_,_,hs⟩ := measurable_riemann_mapping hk
  obtain ⟨H,u,v,h,_⟩ := hs d
  refine ⟨H,⟨h.continuous,h.infinity,u,v,?_,h.weak ⊤,h.equation⟩,?_⟩
  · exact memLpLoc_iff.mpr fun K _ _ => (h.source_two hp.le d).restrict K
  · intro G hG
    obtain ⟨a,b,hg⟩ := hG.solution d
    exact (solution_unique hk d le_rfl hp.le hg h).1

end LeanLibrary.Beltrami
