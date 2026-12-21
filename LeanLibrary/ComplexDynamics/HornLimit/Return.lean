module

public import LeanLibrary.ComplexDynamics.HornLimit.Compare

/-! HornLimit — Return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornLimit

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

theorem outgoing (hZ : Reference Qzero Z) (hx : 1 < x.re) :
    lavaurs (-1) (start Z x) = trace (x-1) := by
  rw [lavaurs,(identifies hZ.toParametrization hx.le).2.1,add_comm,sub_eq_add_neg]

theorem through (b : Run d p l C δ P Q)
    (hZ : Reference Qzero Z) (hx : 1 < x.re)
    {ι : Type*} {L : Filter ι} {i : ι → ℕ} {a : ι → ℂ}
    (hi : Tendsto i L atTop) (ha : Tendsto a L (𝓝 x)) :
    Tendsto (fun j => (quadraticMap (plane (d (i j)) (p (i j))))^[d (i j)+1]
      (row (d (i j)) (P (i j)) (p (i j)) (a j))) L (𝓝 (trace (x-1))) := by
  rw [← outgoing hZ hx]
  have hh := transit_joint (inside hZ.toParametrization hx.le) (-1)
  have hu : Tendsto (fun j => (p (i j),row (d (i j)) (P (i j)) (p (i j)) (a j))) L
      (𝓝 ((-1:ℂ),start Z x)) :=
    (b.central.comp hi).prodMk_nhds ((b.points hZ hx).eval hi ha)
  have he := hh.comp ((b.large.comp hi).prodMk hu)
  simp only [comp_def] at he
  exact he

theorem through_horn (b : Run d p l C δ P Q) (hC : 0 < C) (hx : 1 < x.re)
    (hr : trace (x-1) ∈ basin) (ht : turn x ∈ ball (0:ℂ) (3/2)) :
    Joint (fun i z => horn (Q i) (p i) (turn z)) x (mark (trace (x-1))) := by
  obtain ⟨Z,hZ⟩ := reference_exists
    (show Qzero ∈ baseClass from (show Based Qzero univ from Or.inl ⟨rfl,rfl⟩).base)
  obtain ⟨m,hm,hl⟩ := ((common_entry hZ.toParametrization isCompact_singleton
    (singleton_subset_iff.mpr hr)).and (eventually_ge_atTop (l+3))).exists
  obtain ⟨hv,he⟩ := hm _ (mem_singleton _)
  have hc := b.clock_limit hZ hv he
  have hh := hc.eval (index_limit (x := x)) (through b hZ hx index_limit point_limit)
  have ha : Continuous turn := by unfold turn;fun_prop
  refine (ha.continuousAt.tendsto.comp hh).congr' ?_
  have hw : ∀ᶠ z in 𝓝 x, 1 < z.re ∧ z.re < x.re+1 :=
    (continuous_re.continuousAt.eventually (lt_mem_nhds hx)).and
      (continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  filter_upwards [point_limit.eventually hw,point_limit.eventually
    (ha.continuousAt.eventually (isOpen_ball.mem_nhds ht)),
    index_limit.eventually (b.data.and b.member),
    index_limit.eventually (b.large_real.eventually (eventually_ge_atTop (2*C+(x.re+1)+m+6)))]
      with j hj ht' h₁ h₂
  exact (forward h₁.1 h₁.2 hC hl h₂ hj.1 hj.2.le ht').symm

end LeanLibrary.HornLimit
