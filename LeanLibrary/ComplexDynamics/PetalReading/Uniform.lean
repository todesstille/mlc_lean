module

public import LeanLibrary.ComplexDynamics.PetalReading.Entry

/-! PetalReading — Uniform. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalReading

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

theorem late {K : Set ℂ} (hk : IsCompact K) (hb : K ⊆ basin) : ∀ᶠ m : ℕ in atTop,
    ∀ {d : ℕ → ℕ} {p : ℕ → ℂ} {l C δ} {P Q : ℕ → ℂ → ℂ → ℂ},
    Run d p l C δ P Q → ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ K,
      ready (d i) l m C δ (P i) (p i) z ∧
      dist (clock (d i) m C δ (P i) (p i) z) (coord z) < ε ∧
      dist (printMark (d i) m C δ (P i) (p i) z) (LeanLibrary.MarkedProjection.mark z) < ε := by
  obtain ⟨Z,hZ⟩ := reference_exists
    (show Qzero ∈ baseClass from (show Based Qzero univ from Or.inl ⟨rfl,rfl⟩).base)
  filter_upwards [common_entry hZ.toParametrization hk hb] with m hm d p l C δ P Q b ε hε
  apply LeanLibrary.AnalyticMotion.compact hk
  intro z hz
  have hc := (LeanLibrary.LavaursAccess.incoming_analytic z (hb hz)).continuousAt
  have ha : Continuous turn := by unfold turn;fun_prop
  have ht := b.clock_limit hZ (hm z hz).1 (hm z hz).2
  have hg := ht.dist (hc.tendsto.comp point_limit)
  have he := (ha.continuousAt.tendsto.comp ht).dist
    (ha.continuousAt.tendsto.comp (hc.tendsto.comp point_limit))
  rw [dist_self] at he hg
  filter_upwards [b.entry hZ (hm z hz).1 (hm z hz).2 univ_mem,hg.eventually (gt_mem_nhds hε),
    he.eventually (gt_mem_nhds hε)] with q hq h₁ h₂ using ⟨hq.1,h₁,h₂⟩

/-- Uniform in the whole parameter neighborhood, regardless of relative speed. -/
theorem uniformize {R : ℕ → ℂ → Prop} (hd : 0 < δ)
    (h : ∀ {d : ℕ → ℕ} {p : ℕ → ℂ}, Run d p l C δ (fun i => P (d i))
      (fun i => Q (d i)) → ∀ᶠ i in atTop, R (d i) (p i))
    (hdata : ∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) :
    ∃ r > 0, r ≤ δ ∧ ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r, R n u := by
  by_contra ht
  have hb (i : ℕ) : ∃ n ≥ i, ∃ u ∈ ball (-1:ℂ) (min δ (1/((i:ℝ)+1))), ¬ R n u := by
    by_contra! hh
    exact ht ⟨_,lt_min hd (by positivity),min_le_left _ _,
      (eventually_ge_atTop i).mono fun n hn => hh n hn⟩
  choose d hn p hp hbad using hb
  have hl := tendsto_atTop_mono hn tendsto_id
  have ht' : Tendsto p atTop (𝓝 (-1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
      with i hi
    exact (mem_ball.mp (hp i)).trans_le ((min_le_right _ _).trans hi.le)
  obtain ⟨i,hi⟩ := (h (d := d) (p := p) ⟨hl,ht',hl.eventually hdata,
    Eventually.of_forall fun i => ball_subset_ball (min_le_left _ _) (hp i)⟩).exists
  exact hbad i hi

end LeanLibrary.PetalReading
