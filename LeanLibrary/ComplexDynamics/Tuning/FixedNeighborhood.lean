module

public import LeanLibrary.ComplexDynamics.Tuning.ShrinkingTransfer

/-! A fixed compact neighborhood detects the moving four-ray filled set.
We first control the regular part of the return up to both vertices. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a t z : ℂ} {r : ℝ} {U : Set ℂ}

open LeanLibrary.ReturnFilledSet
variable {A : Set ℂ}
variable {G H : ℂ ≃ₜ ℂ} {u v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {K V : Set ℂ} {x y : ℂ}
variable {B D J : Set ℂ} {P : ℂ → ℂ} {L : ℂ ≃ₜ ℂ}
variable {n : ℕ} {c : ℂ}
variable {Z : ℂ → ℂ → ℂ}
variable {S : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn
variable {M : ℂ → ℂ ≃ₜ ℂ}

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {α β : ℝ} {w : ℂ} {m : ℕ}

open LeanLibrary.RepellingDisk LeanLibrary.ClosedReturnMap LeanLibrary.ReturnMembership
open LeanLibrary.BoundaryExtension LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.WindowTransport LeanLibrary.QuadraticContact

/-- Local estimates on the central filled set extend to all orbits staying
in any fixed compact subset of the original domain. -/
theorem on_staying_orbits (G : Geometry c α β m x y U D V)
    (hk : IsCompact K) (hi : K ⊆ D) {P : ℂ → ℂ → Prop}
    (h : ∀ z ∈ trapped c (m+1) U, ∀ {T Z : ℕ → ℂ}, Tendsto T atTop (𝓝 c) →
      Tendsto Z atTop (𝓝 z) →
      (∀ i, Z i ∈ staysIn ((quadraticMap (T i))^[m+1]) K) → ∃ i, P (T i) (Z i)) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ staysIn ((quadraticMap t)^[m+1]) K, P t z := by
  by_contra hn
  obtain ⟨T,ht,hT⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [not_forall] at hT
  choose Z hZ hb using hT
  obtain ⟨z,_,s,hs,hz⟩ := hk.tendsto_subseq (x:=Z) fun i => hZ i 0
  have hh : z ∈ trapped c (m+1) U := by
    rw [← G.thick.exactSet]
    intro j
    apply hi
    have hc := joint_power (Y:=fun a => (quadraticMap a)^[m+1])
      (smooth_iterate (m+1)).continuous j
    exact hk.isClosed.mem_of_tendsto
      (hc.continuousAt.tendsto.comp ((ht.comp hs.tendsto_atTop).prodMk_nhds hz))
      (.of_forall fun i => hZ (s i) j)
  obtain ⟨i,hi⟩ := h z hh (ht.comp hs.tendsto_atTop) hz (fun i => hZ (s i))
  exact hb (s i) hi

/-- Repulsion persists on disks of one fixed radius around moving marks. -/
theorem moving_expansion {X : ℂ → ℂ} (ha : ContinuousAt X c)
    (hr : 1 < ‖deriv ((quadraticMap c)^[n]) (X c)‖) :
    ∃ r > 0, ∀ᶠ t in 𝓝 c, (quadraticMap t)^[n] (X t) = X t →
      ExpandingDisk ((quadraticMap t)^[n]) (X t) r := by
  obtain ⟨S,hS,he,hd⟩ := joint_secant n
  obtain ⟨L,hL,hb⟩ := exists_between hr
  have hs : L < ‖S (c,X c,X c)‖ := by rw [hd]; exact hb
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp
    (hS.norm.continuousAt.eventually (eventually_gt_nhds hs))
  have hp := half_pos hδ
  refine ⟨δ/2,hp,?_⟩
  filter_upwards [ball_mem_nhds c hδ,ha.eventually (ball_mem_nhds _ hp)] with t ht hx
  intro hf
  refine ⟨hp,hf,L,hL,?_⟩
  intro z hz
  have hb' : dist (t,z,X t) (c,X c,X c) < δ := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt ht (max_lt ((dist_triangle z (X t) (X c)).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hx)).trans_eq (add_halves δ)))
      ((mem_ball.mp hx).trans (half_lt_self hδ)))
  calc
    _ ≤ dist z (X t) * ‖S (t,z,X t)‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hh hb').le dist_nonneg
    _ = dist ((quadraticMap t)^[n] z) (X t) := by
      rw [dist_eq_norm,← norm_mul,← he,hf,dist_eq_norm]
variable {T Y X : ℕ → ℂ} {I : ℕ → Set ℂ}

/-- For points outside the moving piece which approach the central small
filled set, their next returns must converge to the fixed vertex. -/
theorem exterior_return_limit (G : Geometry c α β m x y U D V)
    (hz : z ∈ trapped c (m+1) U) (ht : Tendsto T atTop (𝓝 c))
    (hZ : Tendsto X atTop (𝓝 z))
    {u v : ℕ → ℂ} (hM : ∀ i, MarkedReturn (T i) α β m (u i) (v i) (I i))
    (he : ∀ i, X i ∉ closure (I i)) :
    Tendsto (fun i => (quadraticMap (T i))^[m+1] (X i)) atTop (𝓝 x) := by
  have hc : Tendsto T atTop (𝓝[mandelbrotSet] c) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,.of_forall fun i => (hM i).gap.landing.parameter⟩
  have hb : z ∈ frontier U := by
    by_contra hn
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (isClosed_frontier.isOpen_compl.mem_nhds hn)
    have hd : Disjoint (closedBall z r) (frontier U) :=
      disjoint_left.mpr fun _ hw hf => hs hw hf
    obtain ⟨i,hi,hh,hw⟩ := ((hc.eventually
      (stable_membership (Z:=fun _ => z) G.marked continuousAt_const hn)).and
      ((hc.eventually (boundary_motion G.marked (isCompact_closedBall _ _) hd)).and
      (hZ.eventually (closedBall_mem_nhds _ hr)))).exists
    obtain ⟨ha,hb⟩ := hi _ _ _ (hM i)
    have hm : z ∈ I i := by
      by_contra h'
      exact ha ⟨hb.mpr (trapped_inside hz),fun h => h' (interior_subset h)⟩
    exact he i (subset_closure ((same_membership (isConnected_closedBall hr.le)
      (hM i).piece.degree.source (hh _ _ _ (hM i)) (mem_closedBall_self hr.le) hw).mp hm))
  have hf : (quadraticMap c)^[m+1] z = x := by
    have hv : z ∈ frontier U ∩ trapped c (m+1) U := ⟨hb,hz⟩
    rw [trapped_boundary G.piece.gap G.piece.result] at hv
    rcases hv with rfl | hv
    · exact return_vertex G.piece.gap
    · rw [mem_singleton_iff.mp hv]
      exact G.piece.result.preimage
  exact hf ▸ (show Tendsto (fun i => (quadraticMap (T i))^[m+1] (X i)) atTop
    (𝓝 ((quadraticMap c)^[m+1] z)) from
    (smooth_iterate (m+1)).continuous.continuousAt.tendsto.comp (ht.prodMk_nhds hZ))

/-- The sheet before the last quadratic step stays separated from all
other sheets, even if the base point approaches a vertex. -/
theorem no_sheet_collision (G : Geometry c α β m x y U D V)
    (hz : z ∈ closure U) (ht : Tendsto T atTop (𝓝 c)) (hZ : Tendsto X atTop (𝓝 z))
    {u v : ℕ → ℂ} (hM : ∀ i, MarkedReturn (T i) α β m (u i) (v i) (I i))
    (hf : ∀ i, X i ∈ filled (T i)) (hy : ∀ i, Y i ∈ closure (I i))
    (he : ∀ i, (quadraticMap (T i))^[m] (X i) = (quadraticMap (T i))^[m] (Y i)) :
    ∃ i, X i = Y i := by
  have hm i := (hM i).gap.landing.parameter
  have hY i : Y i ∈ filled (T i) := (filled_iter_iff _ _ m).mp
    ((he i) ▸ (filled_iter_iff _ _ m).mpr (hf i))
  obtain ⟨a,_,s,hs,ha⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq
    (x:=Y) fun i => mem_closedBall_zero_iff.mpr (radius_two (hm i) (hY i))
  have ht' := ht.comp hs.tendsto_atTop
  have hz' := hZ.comp hs.tendsto_atTop
  have hw := piece_limit G.marked (tendsto_nhdsWithin_iff.mpr
    ⟨ht',.of_forall fun i => hm (s i)⟩) ha (u:=u ∘ s) (v:=v ∘ s) (A:=I ∘ s)
    (fun i => hM (s i)) (fun i => hy (s i))
  have he' : (quadraticMap c)^[m] z = (quadraticMap c)^[m] a := by
    have h := (smooth_iterate m).continuous
    exact tendsto_nhds_unique
      ((h.continuousAt.tendsto.comp (ht'.prodMk_nhds hz')).congr' (.of_forall fun i => he (s i)))
      (h.continuousAt.tendsto.comp (ht'.prodMk_nhds ha))
  have hae := G.piece.branch.injective hz hw he'
  subst a
  obtain ⟨S,hS,heS,hd⟩ := joint_secant m
  have hne : S (c,z,z) ≠ 0 := by rw [hd]; exact G.piece.branch.regular _ hz
  obtain ⟨i,hi⟩ := ((hS.continuousAt.tendsto.comp
    (ht'.prodMk_nhds (hz'.prodMk_nhds ha))).eventually_ne hne).exists
  have hh := heS (T (s i)) (X (s i)) (Y (s i))
  rw [he,sub_self] at hh
  exact ⟨s i,sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hi)⟩

/-- Immediately after an excursion outside the marked piece, an orbit
confined to K is still outside and is arbitrarily close to the moving tip. -/
theorem exterior_step (G : Geometry c α β m (wakeMark α c) y U D V)
    (hw : WakeData α β m w) (ho : c ∈ openWake α β w)
    (hk : IsCompact K) (hi : K ⊆ D) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ staysIn ((quadraticMap t)^[m+1]) K,
      ∀ {v A B J}, Geometry t α β m (wakeMark α t) v A B J → z ∉ closure A →
        (quadraticMap t)^[m+1] z ∈ ball (wakeMark α t) r \ closure A := by
  apply on_staying_orbits G hk hi
  intro z hz T X ht hX hK
  by_contra hn
  push Not at hn
  choose v A B J hM hA hF using hn
  have ht' := (marked_multiplier hw ho rfl).1 c ho
  have he := exterior_return_limit G hz ht hX (u:=wakeMark α ∘ T) (v:=v) (I:=A)
    (fun i => (hM i).marked) hA
  have hlim := he.dist (ht'.continuousAt.tendsto.comp ht)
  rw [dist_self] at hlim
  have hn' := hlim.eventually (eventually_lt_nhds hr)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn'
  let s := fun i : ℕ => i + N
  have hs : Tendsto s atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i N)
    tendsto_id
  have hY (i : ℕ) : ∃ a ∈ closure (A (s i)),
      (quadraticMap (T (s i)))^[m] a = (quadraticMap (T (s i)))^[m] (X (s i)) := by
    have hh : (quadraticMap (T (s i)))^[m+1] (X (s i)) ∈ closure (A (s i)) := by
      by_contra hh
      exact hF (s i) ⟨hN (s i) (Nat.le_add_left _ _),hh⟩
    apply (closed_branch_bijective (hM (s i)).piece).surjOn
    rw [iterate_succ_apply'] at hh
    exact closure_mono (hM (s i)).piece.result.subset hh
  choose Y hy heq using hY
  obtain ⟨i,hi'⟩ := no_sheet_collision G (trapped_inside hz) (ht.comp hs) (hX.comp hs)
    (Y:=Y) (u:=wakeMark α ∘ T ∘ s) (v:=v ∘ s) (I:=A ∘ s)
    (fun i => (hM (s i)).marked) (fun i => stays_filled (hM (s i)).piece.gap.landing.left.chart
      (Nat.succ_pos m) hk.isBounded (hK (s i))) hy (fun i => (heq i).symm)
  apply hA (s i)
  change X (s i) = Y i at hi'
  rw [hi']
  exact hy i

/-- Local exactness also holds when the moving critical orbit is not
trapped. No connectedness assumption is imposed on the nearby small set. -/
theorem fixed_neighborhood_exact (G : Geometry c α β m (wakeMark α c) y U D V)
    (hw : WakeData α β m w) (ho : c ∈ openWake α β w)
    (hk : IsCompact K) (hi : K ⊆ D) (hb : trapped c (m+1) U ⊆ interior K) :
    ∀ᶠ t in 𝓝 c, ∀ {v A B J}, Geometry t α β m (wakeMark α t) v A B J →
      staysIn ((quadraticMap t)^[m+1]) K = trapped t (m+1) A := by
  obtain ⟨r,hr,he⟩ := moving_expansion ((marked_multiplier hw ho rfl).1 c ho).continuousAt
    G.repels
  rw [← G.thick.exactSet] at hb
  filter_upwards [he,exterior_step G hw ho hk hi hr,
    trapped_upper G isOpen_interior hb] with t hE hs hu
  intro v A B J H
  refine Subset.antisymm ?_ (trap_stays ((hu H.marked).trans interior_subset))
  have hD := hE (return_vertex H.piece.gap)
  have hc : wakeMark α t ∈ closure A := by
    have hh : wakeMark α t ∈ frontier A ∩ trapped t (m+1) A := by
      rw [trapped_boundary H.piece.gap H.piece.result]
      simp
    exact hh.1.1
  have inside (z : ℂ) (hz : z ∈ staysIn ((quadraticMap t)^[m+1]) K) : z ∈ closure A := by
    by_contra hn
    have out (i : ℕ) : ((quadraticMap t)^[m+1])^[i] z ∉ closure A := by
      induction i with
      | zero => exact hn
      | succ i ih =>
        rw [iterate_succ_apply']
        exact (hs _ (stays_shift hz i) H ih).2
    have heq : (quadraticMap t)^[m+1] z = wakeMark α t := by
      apply stays_at_vertex hD
      intro i
      rw [← iterate_succ_apply,iterate_succ_apply']
      exact (hs _ (stays_shift hz i) H (out i)).1
    exact out 1 (by simpa only [iterate_one,heq] using hc)
  exact fun z hz => ⟨stays_filled H.piece.gap.landing.left.chart (Nat.succ_pos m)
    hk.isBounded hz,fun i => inside _ (stays_shift hz i)⟩

/-- Near any parameter of the open wake in M, a single compact window
tests membership in the marked return locus for *all complex parameters*.
In particular the test does not require extending ray labels outside M. -/
theorem fixed_window_test (G : Geometry c α β m (wakeMark α c) y U D V)
    (hw : WakeData α β m w) (ho : c ∈ openWake α β w)
    (hk : IsCompact K) (hi : K ⊆ D) (hb : trapped c (m+1) U ⊆ interior K) :
    ∀ᶠ t in 𝓝 c, t ∈ returnLocus α β m w ↔ t ∈ staysIn ((quadraticMap t)^[m+1]) K := by
  filter_upwards [fixed_neighborhood_exact G hw ho hk hi hb,(wake_open hw).eventually_mem ho]
    with t ht ht'
  by_cases hm : t ∈ mandelbrotSet
  · obtain ⟨v,A,B,J,H⟩ := milnor_geometry hw hm ht'
    rw [ht H]
    exact (H.tests hw ht').1
  · exact iff_of_false (fun h => hm ((return_locus_compact hw).2.1 h).1)
      (fun h => hm (parameter_of_returns (Nat.succ_pos m) hk h))

end Variation

end LeanLibrary.Tuning
