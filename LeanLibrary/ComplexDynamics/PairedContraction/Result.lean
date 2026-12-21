module

public import LeanLibrary.ComplexDynamics.PairedContraction.Transport
public import LeanLibrary.ComplexDynamics.PairedContraction.Layer
public import LeanLibrary.ComplexDynamics.PairedContraction.TwoLayers
public import LeanLibrary.ComplexDynamics.PairedContraction.JointTransport
public import LeanLibrary.ComplexDynamics.PairedContraction.JointOuter
public import LeanLibrary.ComplexDynamics.PairedContraction.GrowthSum
public import LeanLibrary.ComplexDynamics.PairedContraction.DoubleGrowth
public import LeanLibrary.ComplexDynamics.PairedContraction.SimpleGrowth
public import LeanLibrary.ComplexDynamics.PairedContraction.Choice
public import LeanLibrary.ComplexDynamics.PairedContraction.LowerLoss
public import LeanLibrary.ComplexDynamics.PairedContraction.UpperLoss
public import LeanLibrary.ComplexDynamics.PairedContraction.LinearSupport
public import LeanLibrary.ComplexDynamics.PairedContraction.Continuity
public import LeanLibrary.ComplexDynamics.PairedContraction.TransportSum

public section
noncomputable section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

variable {c : ℂ} {P Q : Set ℂ} {D E : ℝ → ℝ → Set ℂ}
  {p q : ℕ} {z d y e : ℕ → ℂ} {H G : ℂ → ℂ}

/-- The holes transported around one neutral or attracting noncritical cycle. -/
theorem cycle_family (h : Cycle c p z d) (hd : ‖d p‖ ≤ 1) :
    CutFamily c (poles p z) (cycleCut p z d) := by
  let r := fun i => ‖d i‖
  have hr : ∀ i < p, 0 < r i := fun i hi => norm_pos_iff.mpr (h.regular i hi.le)
  exact ⟨(Finset.range p).finite_toSet.image z,
    fun _ _ ht => (cut_data hr ht le_rfl).1,
    fun _ _ ht => (cut_data hr ht le_rfl).2.1,
    fun _ _ => sdiff_subset,
    fun _ _ _ ht hs => (cut_data hr ht hs).2.2,
    fun _ _ hb ho hi => outer_subset r hb ho hi,
    cycle_transport h hd, cycle_layer h⟩

/-- Two families can use the same scale without any separation constant. -/
theorem combine (h : CutFamily c P D) (k : CutFamily c Q E) :
    CutFamily c (P ∪ Q) (jointCut D E) := by
  refine ⟨h.finite.union k.finite, ?_, ?_, ?_, ?_,
    fun _ _ hb ho hi => joint_outer h k hb ho hi, joint_transport h k, ?_⟩
  · intro R t ht
    exact (h.compact R t ht).inter (k.compact R t ht)
  · intro R t ht w hw
    exact fun hm => hm.elim (h.avoids R t ht hw.1) (k.avoids R t ht hw.2)
  · exact fun R t _ hw => h.inside R t hw.1
  · exact fun R t s ht hs => inter_subset_inter (h.smaller R t s ht hs) (k.smaller R t s ht hs)
  · obtain ⟨A, ha⟩ := h.layer
    obtain ⟨B, hb⟩ := k.layer
    refine ⟨A+B, fun R t s ht hs => ?_⟩
    rw [mul_add]
    exact (two_layers (h.compact R t ht) (k.compact R t ht)).trans
      (add_le_add (ha R t s ht hs) (hb R t s ht hs))

/-- The area argument only requires the quantitative cut properties. -/
theorem contraction (h : CutFamily c P D) (hc : ContinuousOn H Pᶜ)
    (hu : UnboundedSupport H) (hg : Growth D H) : ¬ Invariant c P H := by
  intro hi
  obtain ⟨R, w, hw, hn, hwR, hRw, hR⟩ := escape_radius c h.finite hu
  obtain ⟨B, hb, ho, hiB, hdis, hpos⟩ := exterior_mass h.finite hc hw hn hwR hRw
  obtain ⟨K, hk, hp⟩ := h.pull
  obtain ⟨A, ha⟩ := h.layer
  obtain ⟨C, hC, hbound⟩ := hg
  obtain ⟨t, ht, ht', hB, hlt⟩ := choose_scale h hb ho hiB hk hpos A C
  have hs : t ≤ t + K*t^2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨hpre, hsub⟩ := hp R t K ht le_rfl hR
  have lower := mass_loss_lower h hc hi ht hs hb hB hdis hpre hsub
  have upper := mass_loss_upper h hc ht hs hC (hbound R t ht ht') (ha R t _ ht hs)
  exact (not_lt_of_ge (lower.trans upper)) hlt

theorem pair_contraction (h : CutFamily c P D) (k : CutFamily c Q E)
    (hf : ContinuousOn H Pᶜ) (hg : ContinuousOn G Qᶜ)
    (hf' : Growth D H) (hg' : Growth E G) (a b : ℂ)
    (hu : UnboundedSupport (fun w => a * H w + b * G w)) :
    ¬ Invariant c (P ∪ Q) (fun w => a * H w + b * G w) :=
  contraction (combine h k) (sum_continuous hf hg a b) hu (growth_sum hf' hg' a b)

/-- A pair of transported differentials with a common defect cannot
produce a combination with unbounded support after cancellation. -/
theorem defect_obstruction (h : CutFamily c P D) (k : CutFamily c Q E)
    (hf : ContinuousOn H Pᶜ) (hg : ContinuousOn G Qᶜ)
    (hf' : Growth D H) (hg' : Growth E G) {A B : ℂ}
    (hH : ∀ w : ℂ, w ≠ 0 → quadraticMap c w ∉ P →
      (2*w)^2 * (H (quadraticMap c w) - A / (quadraticMap c w - c)) = H w + H (-w))
    (hG : ∀ w : ℂ, w ≠ 0 → quadraticMap c w ∉ Q →
      (2*w)^2 * (G (quadraticMap c w) - B / (quadraticMap c w - c)) = G w + G (-w)) :
    ¬ UnboundedSupport (fun w => B * H w + (-A) * G w) :=
  fun hu => pair_contraction h k hf hg hf' hg' B (-A) hu (cancel_defects hH hG)

/-- Exclusion for a double pole on the first orbit and either type on the second. -/
theorem two_cycle_exclusion (h : Cycle c p z d) (k : Cycle c q y e)
    (hd : ‖d p‖ ≤ 1) (he : ‖e q‖ ≤ 1) (hsep : z 0 ∉ poles q y)
    (u : ℕ → ℂ) (b : ℂ) (ha : AnalyticOnNhd ℂ G (poles q y)ᶜ)
    (hb : Growth (cycleCut q y e) G) :
    ¬ Invariant c (poles p z ∪ poles q y) (fun w => form p z u w + b * G w) := by
  have hD := cycle_family h hd
  have hE := cycle_family k he
  have hf := form_analytic p z u
  have hu := sum_support hD.finite hE.finite hsep hf ha (double_pole u h.pos h.first) b
  have hh := pair_contraction hD hE hf.continuousOn ha.continuousOn (growth_double h u) hb 1 b
  simpa only [one_mul] using hh (by simpa only [one_mul] using hu)

theorem simple_cycle_growth (h : Cycle c p z d) (u : ℕ → ℂ) :
    Growth (cycleCut p z d) (simpleForm p z u) :=
  growth_simple (growth_double h) u

end LeanLibrary.PairedContraction
