module

public import LeanLibrary.ComplexDynamics.Surgery.Result

/-! Choosing the phase of a nonrepelling orbit that belongs to the marked return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

/-- The parameter and the dynamical point can approach independently. -/
theorem piece_limit (h : MarkedReturn c α β m x y U)
    {C Z : ℕ → ℂ} {A : ℕ → Set ℂ} {u v : ℕ → ℂ}
    (hc : Tendsto C atTop (𝓝[mandelbrotSet] c)) (hz : Tendsto Z atTop (𝓝 z))
    (hM : ∀ i, MarkedReturn (C i) α β m (u i) (v i) (A i))
    (ha : ∀ i, Z i ∈ closure (A i)) : z ∈ closure U := by
  by_contra hn
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hn)
  have hd : Disjoint (closedBall z r) (frontier U) :=
    disjoint_left.mpr fun _ hw hf => hs hw hf.1
  have he := stable_membership (Z := fun _ => z) h continuousAt_const (fun hf => hn hf.1)
  obtain ⟨i,hi,hb,hw⟩ := ((hc.eventually he).and
    ((hc.eventually (boundary_motion h (isCompact_closedBall _ _) hd)).and
    (hz.eventually (closedBall_mem_nhds _ hr)))).exists
  have ho := (hM i).piece.degree.source
  have hh := hb _ _ _ (hM i)
  have hi' : Z i ∈ A i := by
    by_contra h'
    exact disjoint_left.mp hh hw ⟨ha i, fun ht => h' (interior_subset ht)⟩
  exact hn ((hi _ _ _ (hM i)).2.mp (subset_closure
    ((same_membership (isConnected_closedBall hr.le) ho hh hw (mem_closedBall_self hr.le)).mp hi')))

/-- The marked phase is chosen by convergence of the return orbit of the
critical value, independently of the phase in the attracting orbit data. -/
theorem attracting_phase (hw : WakeData α β m w) (hc : c ∈ returnLocus α β m w)
    (hne : c ≠ w) (hl : c ∈ locus (m+1)) :
    ∃ z, ‖z‖ ≤ 2 ∧ (c,z) ∈ marked (m+1) disk ∧
      (quadraticMap c)^[m+1] z = z ∧ value (m+1) (c,z) = mu (m+1) c ∧
      ∃ x y U, MarkedReturn c α β m x y U ∧ z ∈ closure U := by
  obtain ⟨ho,y,U,D,V,G,_⟩ := ((return_locus_iff hw).mp hc).resolve_left hne
  obtain ⟨x,ha⟩ := hl
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (basin_data ha).1
  have he := same_value ha ⟨j,Finset.mem_range.mp hj,rfl⟩
  have hp : IsPeriodicPt (quadraticMap c) (m+1) x := ha.period ▸ isPeriodicPt_minimalPeriod _ _
  have hx : Attracts (m+1) c ((quadraticMap c)^[j] x) :=
    ⟨ha.pos,(minimalPeriod_apply_iterate (show x ∈ periodicPts (quadraticMap c) from
      ⟨m+1,ha.pos,hp⟩) j).trans ha.period, he ▸ ha.attracting⟩
  refine ⟨_,(marked_bounds hx G.piece.gap.landing.parameter).2,
    ⟨hx.period,by simpa only [disk,mem_ball,dist_zero_right] using hx.attracting⟩,
    (hp.apply_iterate j).eq,
    (mu_eq hx).symm,_,_,_,G.marked,?_⟩
  exact isClosed_closure.mem_of_tendsto hj' (Eventually.of_forall ((G.tests hw ho).2.1.mp hc))

/-- Any limit of interior parameters and their multipliers has a corresponding
fixed point in the small filled set, as long as the ray portrait persists. -/
theorem phase_limit (hw : WakeData α β m w) (M : Geometry c α β m x y U D V)
    {C : ℕ → ℂ} (ht : ∀ i, C i ∈ returnLocus α β m w) (hne : ∀ i, C i ≠ w)
    (hl : ∀ i, C i ∈ locus (m+1)) (hc : Tendsto C atTop (𝓝 c))
    (hm : Tendsto (mu (m+1) ∘ C) atTop (𝓝 t)) :
    ∃ z ∈ staysIn ((quadraticMap c)^[m+1]) D,
      (quadraticMap c)^[m+1] z = z ∧ value (m+1) (c,z) = t ∧
      (t ≠ 1 → minimalPeriod (quadraticMap c) z = m+1) := by
  choose Z hb hmark hf hv u v A hM hZ using fun i => attracting_phase hw (ht i) (hne i) (hl i)
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq
    (x := Z) (fun i => by simpa only [mem_closedBall,dist_zero_right] using hb i)
  have hc' := hc.comp hφ.tendsto_atTop
  have hh := hc'.prodMk_nhds hz
  have hfix : IsFixedPt ((quadraticMap c)^[m+1]) z :=
    tendsto_nhds_unique (((joint_continuity (m+1)).1.continuousAt.tendsto.comp hh).congr'
      (Eventually.of_forall fun i => hf (φ i))) hz
  have he : z ∈ closure U :=
    piece_limit M.marked (tendsto_nhdsWithin_iff.mpr ⟨hc',Eventually.of_forall
      fun i => (hM (φ i)).gap.landing.parameter⟩) hz
      (u := u ∘ φ) (v := v ∘ φ) (A := A ∘ φ) (fun i => hM (φ i)) (fun i => hZ (φ i))
  have hv' : value (m+1) (c,z) = t :=
    tendsto_nhds_unique ((joint_continuity (m+1)).2.continuousAt.tendsto.comp hh)
      ((hm.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => (hv (φ i)).symm))
  have hmk : (c,z) ∈ closure (marked (m+1) disk) :=
    mem_closure_of_tendsto hh (Eventually.of_forall fun i => hmark (φ i))
  refine ⟨z,(M.orbit_description z).mpr ⟨?_,?_⟩,hfix.eq,hv',
    fun hn => no_period_drop (Nat.succ_pos m) hmk hfix.eq (hv'.trans_ne hn)⟩
  · exact isBounded_singleton.subset (range_subset_iff.mpr fun j => (hfix.iterate j).eq)
  · intro j
    rw [(hfix.iterate j).eq]
    exact he

/-- The multiplier chart with its value fixed at the actual root. -/
theorem rooted_chart (hr : IsRoot (m+1) J w) :
    ∃ F, DiskChart (m+1) J F ∧ F 1 = w := by
  obtain ⟨⟨d,hd,rfl⟩,hf,hp⟩ := hr
  obtain ⟨F,hF⟩ := extension (Nat.succ_pos m) hd
  exact ⟨F,chart_of_extension (Nat.succ_pos m) hF,root_value (Nat.succ_pos m) hF hf hp
    (fun h h' h'' => root_label h h' h'')⟩

theorem central_multiplier (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hj : closure J ⊆ returnLocus α β m w) (hF : DiskChart (m+1) J F)
    (ht : t ∈ closedDisk) (M : Geometry (F t) α β m x y U D V) :
    ∃ z ∈ staysIn ((quadraticMap (F t))^[m+1]) D,
      (quadraticMap (F t))^[m+1] z = z ∧ value (m+1) (F t,z) = t ∧
      (t ≠ 1 → minimalPeriod (quadraticMap (F t)) z = m+1) := by
  have hh : t ∈ closure disk := by rwa [disk,closure_ball _ one_ne_zero]
  obtain ⟨l,hl,hl'⟩ := mem_closure_iff_seq_limit.mp hh
  have hi (i : ℕ) := hF.inside.backward (hl i)
  have hn (i : ℕ) : F (l i) ≠ w := fun he =>
    hr.2.1.2 (mem_interior_iff_mem_nhds.mpr (he ▸ hF.inside.domain.mem_nhds (hi i)))
  obtain ⟨_,_,hU,hA,_⟩ := hF.holomorphic
  refine phase_limit (C := F ∘ l) hw M (fun i => hj (subset_closure (hi i))) hn
    (fun i => hF.inside.locus_subset (hi i)) ((hA t (hU ht)).continuousAt.tendsto.comp hl') ?_
  exact hl'.congr' (Eventually.of_forall fun i => (hF.inside.right (hl i)).symm)

end LeanLibrary.Tuning
