module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Secant
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Geometric
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Cancellation
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Order
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Divisor
public import LeanLibrary.ComplexDynamics.BoundaryExtension.ExactImage
public import LeanLibrary.ComplexDynamics.BoundaryExtension.ExactCapture
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Slope
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Translation
public import LeanLibrary.ComplexDynamics.BoundaryExtension.LongMultiplier
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Inverse
public import LeanLibrary.ComplexDynamics.BoundaryExtension.NewCycle
public import LeanLibrary.ComplexDynamics.BoundaryExtension.SplitValue
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Puncture
public import LeanLibrary.ComplexDynamics.BoundaryExtension.SplitCapture
public import LeanLibrary.ComplexDynamics.BoundaryExtension.CompactSheet
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Trace
public import LeanLibrary.ComplexDynamics.BoundaryExtension.ClosureImage
public import LeanLibrary.ComplexDynamics.BoundaryExtension.FullCircle
public import LeanLibrary.ComplexDynamics.BoundaryExtension.InteriorGraph
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Edge
public import LeanLibrary.ComplexDynamics.BoundaryExtension.InteriorValues
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Witness
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Slice
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Component
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Identify
public import LeanLibrary.ComplexDynamics.BoundaryExtension.DoubleBall
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Lens
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Overlap
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Glue
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Germ
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Transfer
public import LeanLibrary.ComplexDynamics.BoundaryExtension.TransferJets
public import LeanLibrary.ComplexDynamics.BoundaryExtension.Interior
public import LeanLibrary.ComplexDynamics.BoundaryExtension.ClosedImage
public import LeanLibrary.ComplexDynamics.BoundaryExtension.CircleImage

/-!
# Analytic extension of the inverse multiplier map

This part of Milnor's Theorem 6.5 extends the parameter map across
the entire unit circle and distinguishes the two kinds of root.
We use marked limits, the local inverse for an exact-period mark,
and the satellite splitting for a shorter mark. No global
nonrepelling-cycle uniqueness is assumed.
-/

public section
noncomputable section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {p d q : ℕ} {b c l z : ℂ} {F g : ℂ → ℂ}

/-- For a multiplier-one return, its multiples have no extra nearby roots. -/
theorem period_rigidity (hp : 0 < p) (hd : 0 < d) (hdp : d ∣ p)
    (hw : (c,z) ∈ closure (marked p disk)) (hf : (quadraticMap c)^[d] z = z)
    (hv : value d (c,z) = 1) : d = p := by
  obtain ⟨k, rfl⟩ := hdp
  obtain ⟨D, ha, hs, he⟩ := joint_secant d
  obtain ⟨A, hA, hval, h⟩ := return_factor ha hs hf ((he c z).trans hv) k
  have hk : 0 < k := Nat.pos_of_mul_pos_left hp
  exact equal_period_of_nearby_return hd (Nat.le_mul_of_pos_right d hk) hw
    (short_return hk hA hval h)

/-- The drop factor is the exact order of the shorter multiplier. -/
theorem primitive_drop (hp : 0 < p) (hw : (c,z) ∈ closure (marked p disk))
    (hf : (quadraticMap c)^[p] z = z) (hne : minimalPeriod (quadraticMap c) z ≠ p) :
    value p (c,z) = 1 ∧ SatelliteMark p c z := by
  have hv : value p (c,z) = 1 := by
    by_contra hn
    exact hne (no_period_drop hp hw hf hn)
  have hfix : IsPeriodicPt (quadraticMap c) p z := hf
  let d := minimalPeriod (quadraticMap c) z
  have hd : 0 < d := hfix.minimalPeriod_pos hp
  have hdvd : d ∣ p := hfix.minimalPeriod_dvd
  have hy : (quadraticMap c)^[d] z = z := iterate_minimalPeriod
  obtain ⟨q, hq⟩ := hdvd
  have hpos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hp : 0 < d*q)
  have hlarge : 1 < q := by
    have hs : q ≠ 1 := fun e => hne (by simpa [e, d] using hq.symm)
    omega
  refine ⟨hv, d, q, hd, hlarge, hq, rfl, order_of_drop hd hpos ?_ ?_⟩
  · have e := (period_power hd (show d ∣ p from ⟨q,hq⟩) hy).2.symm.trans hv
    rwa [hq, Nat.mul_div_cancel_left _ hd] at e
  · intro r hr hrq he
    obtain ⟨hfix', hval⟩ := return_on_divisor hd hy he
    have hdiv : d*r ∣ p := hq.symm ▸ (Nat.mul_dvd_mul_left d hrq)
    exact (period_rigidity hp (Nat.mul_pos hd hr) hdiv hw hfix' hval).trans hq

/-- A branch above a neutral point whose exact period is preserved. -/
theorem exact_branch (hp : 0 < p) (he : minimalPeriod (quadraticMap c) z = p)
    (hv : value p (c,z) = l) (hl : ‖l‖ = 1) :
    ∃ F, Branch p c z l F ∧ Shape p c z l F := by
  change deriv ((quadraticMap c)^[p]) z = l at hv
  have h := nonrepelling_parameter hp he (by rw [hv, hl])
  dsimp only at h
  rw [hv] at h
  obtain ⟨g, y, h, h1, hreg⟩ := h
  obtain ⟨hD, hDD⟩ := translate_jets c h.param
  refine ⟨fun u => c + g u, ⟨analyticAt_const.fun_add h.param, by simp [h.base],
    exact_realizes h, exact_captures h⟩, Or.inl ⟨he, ?_, ?_⟩⟩
  · intro hn
    rw [hD]
    exact regular_of_injective h.param (hreg hn)
  · intro hroot
    rw [hD, hDD]
    exact (h1 hroot).2

/-- At a satellite the inverse of the *new* multiplier is regular. -/
theorem satellite_branch (hs : SatelliteMark p c z) :
    ∃ F, Branch p c z 1 F ∧ Shape p c z 1 F := by
  obtain ⟨d, q, hd, hq, rfl, he, hr⟩ := hs
  obtain ⟨x, μ, R, hx, ha, ho, hm, hR, hsplit, hcycle⟩ :=
    quadratic_satellite hd hq he hr
  obtain ⟨g, hg⟩ := coordinate_of_regular ha (long_regular hd hq he hr hx hm)
  obtain ⟨hag, hg0, hdg, hright, ht⟩ := inverse_at_one hg ho
  have hnew : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ y,
      minimalPeriod (quadraticMap (c+t)) y = d*q ∧ deriv ((quadraticMap (c+t))^[d*q]) y = μ t := by
    filter_upwards [hcycle univ univ_mem] with t he'
    obtain ⟨y, _, h⟩ := he'
    exact ⟨y, h⟩
  refine ⟨fun u => c + g u, ⟨analyticAt_const.fun_add hag, by simp [hg0],
    satellite_realizes hright ht hnew, satellite_captures hR hg.left ?_⟩, ?_⟩
  · filter_upwards [to_increment (z := z) hsplit] with w hw
    intro hn hy hper
    have hl := hw hn
    simp only [family, add_sub_cancel] at hl
    exact split_value hd hq hl hy hper
  · exact Or.inr ⟨rfl, ⟨d,q,hd,hq,rfl,he,hr⟩, (translate_jets c hag).1.trans_ne hdg⟩

private theorem trace_closure (hp : 0 < p) (b : ℂ) :
    (fun w : ℂ × ℂ => (w.1,value p w)) '' closure (sheet p b) = closure (traceSet p b) := by
  rw [compact_closure_image (compact_sheet b hp)
    (continuous_fst.prodMk (joint_continuity p).2), image_trace b hp]

/-- Every boundary multiplier has a limit mark reached through this component. -/
theorem landing_exists (hp : 0 < p) (hb : b ∈ locus p) (hl : ‖l‖ = 1) :
    ∃ c z, Landing p b c z l := by
  have hk : IsCompact (closure (traceSet p b)) := by
    rw [← trace_closure hp b]
    exact (compact_sheet b hp).image (continuous_fst.prodMk (joint_continuity p).2)
  obtain ⟨c, hc⟩ := trace_above hl hk (component_bijection hp hb).surjOn
  have hfront := edge_of_trace hl hc (fun h => graph_value h hc)
  rw [← trace_closure hp b] at hc
  obtain ⟨⟨a,z⟩, hw, hpair⟩ := hc
  have hac : a = c := congrArg Prod.fst hpair
  subst a
  have hsub : sheet p b ⊆ marked p closedDisk :=
    fun w h => ⟨h.2.1, ball_subset_closedBall h.2.2⟩
  have hf := (marked_limit (K := closedDisk) isClosed_closedBall (joint_continuity p).1
    (joint_continuity p).2 (closure_mono hsub hw)).1
  exact ⟨c, z, hfront, hw, hf, congrArg Prod.snd hpair⟩

theorem landing_branch (hp : 0 < p) (hl : ‖l‖ = 1) (h : Landing p b c z l) :
    ∃ F, Branch p c z l F ∧ Shape p c z l F := by
  by_cases he : minimalPeriod (quadraticMap c) z = p
  · exact exact_branch hp he h.mult hl
  have hw : (c,z) ∈ closure (marked p disk) :=
    closure_mono (show sheet p b ⊆ marked p disk from fun _ hm => hm.2) h.mark
  obtain ⟨hv, hs⟩ := primitive_drop hp hw h.fixed he
  rw [h.mult.symm.trans hv]
  exact satellite_branch hs

/-- On the interior portion of a small disk the branch stays on the correct sheet. -/
theorem branch_agrees (hp : 0 < p) (hg : Uniformizes p (region p b) g)
    (h : Landing p b c z l) (hf : Branch p c z l F) :
    ∀ᶠ u in 𝓝 l, u ∈ disk → F u = g u := by
  obtain ⟨r, hr, hc, hm, he⟩ := slice_ball hf.analytic (branch_inside hp hf)
  exact slice_agrees hg hr (slice_component hc hm
    (meets_region h hf _ (ball_mem_nhds _ hr))) he

private theorem local_disks (hp : 0 < p) (hb : b ∈ locus p)
    (hg : Uniformizes p (region p b) g) (a : closedDisk) :
    ∃ (F : ℂ → ℂ) (r : ℝ), 0 < r ∧ AnalyticOnNhd ℂ F (ball (a : ℂ) (2*r)) ∧
      EqOn F g (ball (a : ℂ) (2*r) ∩ disk) := by
  have hn : ‖(a : ℂ)‖ ≤ 1 := by simpa [closedDisk] using a.property
  rcases hn.eq_or_lt with hl | hlt
  · obtain ⟨c,z,h⟩ := landing_exists hp hb hl
    obtain ⟨F, hf, _⟩ := landing_branch hp hl h
    exact ⟨F, double_ball hf.analytic (branch_agrees hp hg h hf)⟩
  · have hd : (a : ℂ) ∈ disk := by simpa [disk] using hlt
    exact ⟨g, double_ball (hg.inverse _ hd) (Eventually.of_forall fun _ _ => rfl)⟩

/-- A single function analytic on a neighborhood of the entire closed disk. -/
theorem analytic_extension (hp : 0 < p) (hb : b ∈ locus p)
    (hg : Uniformizes p (region p b) g) :
    ∃ F, AnalyticOnNhd ℂ F closedDisk ∧ EqOn F g disk := by
  choose U r hr ha he using local_disks hp hb hg
  have hsub (x : closedDisk) : ball (x : ℂ) (r x) ⊆ ball (x : ℂ) (2*r x) :=
    ball_subset_ball (by linarith [hr x])
  have hover : ∀ x y : closedDisk, ∀ w ∈ ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y),
      U x w = U y w := by
    intro x y w hw
    obtain ⟨z,hz,hd⟩ := lens_meets_disk x.property y.property hw.1 hw.2
    exact analytic_overlap (ha x) (ha y) (he x) (he y) hz hd
      (show w ∈ _ from ⟨hsub x hw.1, hsub y hw.2⟩)
  obtain ⟨F, hF⟩ := glue_balls r U hover
  refine ⟨F, ?_, ?_⟩
  · intro l hl
    let x : closedDisk := ⟨l,hl⟩
    have hm : l ∈ ball (x : ℂ) (r x) := mem_ball_self (hr x)
    apply (ha x l (hsub x hm)).congr
    filter_upwards [isOpen_ball.mem_nhds hm] with u hu
    exact (hF x hu).symm
  · intro l hl
    let x : closedDisk := ⟨l,ball_subset_closedBall hl⟩
    have hm : l ∈ ball (x : ℂ) (r x) := mem_ball_self (hr x)
    exact (hF x hm).trans (he x ⟨hsub x hm,hl⟩)

/-- Every mark reached from this component above l yields the same
parameter and the same analytic germ at l. This fixes l, not c. -/
theorem landing_identification (hp : 0 < p) (hg : Uniformizes p (region p b) F)
    (ha : AnalyticOnNhd ℂ F closedDisk) (hl : ‖l‖ = 1) (h : Landing p b c z l) :
    F l = c ∧ Branch p c z l F ∧ Shape p c z l F := by
  obtain ⟨U, hu, hs⟩ := landing_branch hp hl h
  have he := agree_at_circle hl hu.analytic (ha l (by simp [closedDisk, hl]))
    (branch_agrees hp hg h hu)
  exact ⟨he.eq_of_nhds.symm.trans hu.base, transfer_branch h.mult hu he, transfer_shape hs he⟩

/-- Holomorphic extension across the circle, including the root. -/
theorem extension (hp : 0 < p) (hb : b ∈ locus p) : ∃ F, Extends p b F := by
  obtain ⟨g, hg⟩ := uniformization hp hb
  obtain ⟨F, ha, he⟩ := analytic_extension hp hb hg
  have hi := transfer_interior hg he
  have hclosed := image_closed_disk hi ha
  have hbdy : ∀ l : ℂ, ‖l‖ = 1 → ∃ z, Landing p b (F l) z l ∧
      Branch p (F l) z l F ∧ Shape p (F l) z l F := by
    intro l hl
    obtain ⟨c,z,h⟩ := landing_exists hp hb hl
    obtain ⟨hc, hF, hs⟩ := landing_identification hp hi ha hl h
    rw [hc]
    exact ⟨z, h, hF, hs⟩
  refine ⟨F, hi, ha, hclosed, image_circle hi hclosed ?_, hbdy⟩
  intro l hl
  obtain ⟨z, h, _⟩ := hbdy l hl
  exact h.edge

/-- Off the root the limiting mark still has period p and the parameter
map is locally regular on the whole closed disk. -/
theorem regular_except_one (h : Extends p b F) (hl : l ∈ closedDisk) (hn : l ≠ 1) :
    deriv F l ≠ 0 ∧ ∃ z, minimalPeriod (quadraticMap (F l)) z = p ∧ value p (F l,z) = l := by
  have hu : ‖l‖ ≤ 1 := by simpa [closedDisk] using hl
  rcases hu.eq_or_lt with he | hlt
  · obtain ⟨z, hz, _, hs⟩ := h.boundary l he
    rcases hs with ⟨hp, hd, _⟩ | ⟨he', _⟩
    · exact ⟨hd hn, z, hp, hz.mult⟩
    · exact (hn he').elim
  · have hd : l ∈ disk := by simpa [disk] using hlt
    obtain ⟨z,hz⟩ := h.inside.locus_subset (h.inside.backward hd)
    exact ⟨h.inside.inverse_regular l hd, z, hz.period, (mu_eq hz).symm.trans (h.inside.right hd)⟩

/-- A primitive root is a simple critical point. At a satellite root
the drop factor is the exact order of the parent multiplier. -/
theorem root_alternative (h : Extends p b F) :
    ∃ z, Landing p b (F 1) z 1 ∧
      ((minimalPeriod (quadraticMap (F 1)) z = p ∧
        deriv F 1 = 0 ∧ deriv (deriv F) 1 ≠ 0) ∨
       (SatelliteMark p (F 1) z ∧ deriv F 1 ≠ 0)) := by
  obtain ⟨z, hz, _, hs⟩ := h.boundary 1 norm_one
  refine ⟨z, hz, ?_⟩
  rcases hs with ⟨he, _, hd⟩ | ⟨_, hm, hd⟩
  · exact Or.inl ⟨he, hd rfl⟩
  · exact Or.inr ⟨hm, hd⟩

/-- The extension is canonical as a germ at every closed-disk point. -/
theorem extension_unique {G : ℂ → ℂ} (h : Extends p b F) (k : Extends p b G)
    (hl : l ∈ closedDisk) : F =ᶠ[𝓝 l] G := by
  have he : ∀ u ∈ disk, F u = G u := by
    intro u hu
    exact (k.inside.left (h.inside.backward hu)).symm.trans (congrArg G (h.inside.right hu))
  have hu : ‖l‖ ≤ 1 := by simpa [closedDisk] using hl
  rcases hu.eq_or_lt with h1 | hlt
  · exact agree_at_circle h1 (h.analytic _ hl) (k.analytic _ hl) (Eventually.of_forall he)
  · have hd : l ∈ disk := by simpa [disk] using hlt
    filter_upwards [(show IsOpen disk from isOpen_ball).mem_nhds hd] with u hu
    exact he u hu

end LeanLibrary.BoundaryExtension
