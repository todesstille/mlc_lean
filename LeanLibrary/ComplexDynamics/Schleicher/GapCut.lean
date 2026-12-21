module

public import LeanLibrary.ComplexDynamics.Schleicher.TipRays

/-! A canonical separating pair for all exterior parameters in a branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.ParameterRayCuts LeanLibrary.Tuning LeanLibrary.MarkedWake
open LeanLibrary.WakeBoundary LeanLibrary.PeriodicParameterPair LeanLibrary.ParabolicRoots
open LeanLibrary.Tuning.Root LeanLibrary.GapParameters LeanLibrary.TrappedReturn
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.ParameterFibers

variable {x y z u v r : ℂ} {B U M : Set ℂ}
variable {P R : Root} {α β : ℝ} {a b d w : ℂ} {m n : ℕ}
variable {K : Set ℂ}
variable {l q : ℝ}
variable {H : ℂ ≃ₜ ℂ} {A : ℂ → ℂ}

private theorem tip_misses_root (h : P ≠ cusp) (hd : d ∈ attachmentTips) :
    d ≠ P.point := by
  rcases hd with hd|⟨u,hu,hn,⟨n,hk⟩,hl⟩
  · exact (show d = 1/4 from hd).trans_ne
      (nontrivial_root P.parabolic (Root.nontrivial.mpr h)).symm
  exact dyadic_not_root hu hn hk (landing_in_impression hu hl) P

private theorem tuned_member (P : Root) (d : mandelbrotSet) : (P.onM d:ℂ) ∈ P.locus := by
  rw [← P.range_onM]
  exact ⟨d,rfl⟩

theorem copy_minus_tip (P : Root) (d : mandelbrotSet) (hd : (d:ℂ) ∈ attachmentTips) :
    IsConnected (P.locus \ {(P.onM d:ℂ)}) := by
  have he : {z | ∃ e : mandelbrotSet, (e:ℂ) ∈ ({(d:ℂ)} : Set ℂ) ∧ (P.onM e:ℂ) = z} =
      {(P.onM d:ℂ)} := by
    ext z
    constructor
    · rintro ⟨e,he,rfl⟩
      rw [show e = d from Subtype.ext he]
      exact mem_singleton _
    exact fun h => ⟨d,mem_singleton _,Eq.symm h⟩
  rw [← he]
  exact copy_punctures P (singleton_subset_iff.mpr hd)

private theorem off_pair (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x ∈ mandelbrotSet) (hn : x ≠ r) :
    x ∈ (closedTrace u r ∪ closedTrace v r)ᶜ := fun h =>
  h.elim (away_from_trace hu hx hn) (away_from_trace hv hx hn)

/-- Separation from the punctured copy only needs noncoincidence
with the tip, even before deciding whether the landing belongs to it. -/
theorem CantorGap.punctured (h : CantorGap α β m l q) (hp : P ≠ cusp)
    (hw : WakeData α β m P.point) (d : mandelbrotSet) (hd : (d:ℂ) ∈ attachmentTips)
    (hl : ParameterLands (direction l) (P.onM d)) (hq : ParameterLands (direction q) (P.onM d))
    (hu : u ∈ gapArc l q) (hx : ParameterLands u x) (hn : x ≠ (P.onM d:ℂ)) :
    ∀ y ∈ P.locus, y ≠ (P.onM d:ℂ) →
      y ∉ connectedComponentIn (wakeBoundary l q (P.onM d))ᶜ x := by
  let R := P.tune P
  have hr : R.point ∈ P.locus := by
    have hm := isClosed_mandelbrotSet.frontier_subset (root_enters_frontier P.parabolic)
    rw [← P.onM_root P hm]
    exact tuned_member P _
  have hne : R.point ≠ (P.onM d:ℂ) := fun e =>
    tip_misses_root hp hd ((onM_root_iff P P d).mp e.symm)
  obtain ⟨v,hv,he⟩ := formal_parameter_ray R.parabolic
  have ha := parabolic_cantor hw ((P.locus_eq hw).subset hr)
    (show v ∈ parameterAccess R.point from ⟨he,R.time,R.positive,hv.1⟩)
  have hc := arc_separation hl hq h.upper hu hx
    hn hv.1.1 he hne
    (fun h' => disjoint_left.mp h.empty h' ha)
  intro y hy hy' hs
  apply hc
  rw [connectedComponentIn_eq hs]
  apply (copy_minus_tip P d hd).isPreconnected.subset_connectedComponentIn ⟨hy,hy'⟩ _
    (show R.point ∈ P.locus \ {(P.onM d:ℂ)} from ⟨hr,hne⟩)
  exact fun _ hz => off_pair (direction_norm _) (direction_norm _) (P.locus_subset hz.1) hz.2

/-- An angle in a complementary interval which lands outside the copy
lies on the other side of the gap pair from the entire punctured copy. -/
theorem CantorGap.separates (h : CantorGap α β m l q) (hp : P ≠ cusp)
    (hw : WakeData α β m P.point) (d : mandelbrotSet) (hd : (d:ℂ) ∈ attachmentTips)
    (hl : ParameterLands (direction l) (P.onM d)) (hq : ParameterLands (direction q) (P.onM d))
    (hu : u ∈ gapArc l q) (hx : ParameterLands u x) (hn : x ∉ P.locus) :
    ∀ y ∈ P.locus, y ≠ (P.onM d:ℂ) →
      y ∉ connectedComponentIn (wakeBoundary l q (P.onM d))ᶜ x := by
  exact h.punctured hp hw d hd hl hq hu hx (fun e => hn (e.symm ▸ tuned_member P d))

private theorem on_branch_root (hp : P ≠ cusp) (hw : WakeData α β m P.point)
    (ha : AccessMap α β m a b H A)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H)
    (d : mandelbrotSet) (h : TipPair α β m A d u v)
    (hk : AttachedPiece P x (P.onM d) K) (hr : R.point ∈ K) (hn : R.point ≠ (P.onM d:ℂ)) :
    ∀ y ∈ P.locus, y ≠ (P.onM d:ℂ) →
      y ∉ connectedComponentIn (closedTrace u (P.onM d) ∪ closedTrace v (P.onM d))ᶜ R.point := by
  have ho : R.point ∉ P.locus := fun ht => hn (hk.joint.subset ⟨hr,ht⟩)
  obtain ⟨z,hz,hL⟩ := formal_parameter_ray R.parabolic
  have hno : z ∉ angularCantor α β m := by
    intro hz'
    have hper := periodic_multiple hz.1 (Nat.dvd_mul_left R.time (m+1))
    exact ho ((P.locus_eq hw).symm.subset ((return_angle_iff hw R.positive hper hL).mp
      ⟨hper,hz'⟩))
  obtain ⟨l,q,hg,hi⟩ := cantor_gap hw hz.1.1 hno
  obtain ⟨e,he,hl,hq⟩ := hg.landing hw ha hh
  have hs := hg.separates hp hw e (tip_iff_angle.mpr ⟨_,he.angle⟩) hl hq hi hL ho
  have hd : (P.onM d:ℂ) ∈ K ∩ P.locus := hk.joint.symm.subset (mem_singleton _)
  have heq : e = d := by
    by_contra hne
    have hm : (P.onM d:ℂ) ≠ (P.onM e:ℂ) :=
      fun h' => hne (P.closedEmbedding_onM.injective (Subtype.ext h'.symm))
    apply hs _ hd.2 hm
    refine hk.connected.isPreconnected.subset_connectedComponentIn hr ?_ hd.1
    intro w hw'
    apply off_pair (direction_norm _) (direction_norm _) (hk.subset hw')
    rintro rfl
    exact hm (Eq.symm (show (P.onM e:ℂ) = (P.onM d:ℂ) from
      hk.joint.subset ⟨hw',tuned_member P e⟩))
  subst e
  have he' := (h.exact hw ha hh).symm.trans (he.exact hw ha hh)
  rcases pair_eq_pair_iff.mp he' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hs
  rw [union_comm]
  exact hs

/-- A side meeting the branch away from the contact has a parabolic
sample on that same side. This includes points of unknown interior
components of M. -/
private theorem sample_in_branch (hk : AttachedPiece P x r K) (hn : x ≠ r)
    (hu : ‖u‖ = 1) (hl : ParameterLands u r) (hv : ‖v‖ = 1) (hq : ParameterLands v r) :
    ∃ R : Root, R.point ∈ K ∧ R.point ≠ r ∧
      R.point ∈ connectedComponentIn (closedTrace u r ∪ closedTrace v r)ᶜ x := by
  let B := closedTrace u r ∪ closedTrace v r
  let V := connectedComponentIn Bᶜ x
  have hb : IsClosed B := (trace_closed hu hl).union (trace_closed hv hq)
  have ho : IsOpen V := hb.isOpen_compl.connectedComponentIn
  have hno : r ∉ V := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl (mem_insert _ _))
  have hi : x ∈ V := mem_connectedComponentIn (off_pair hu hv (hk.subset hk.contains) hn)
  have ht : ∀ z ∈ K ∩ V, K ∩ V ∈ 𝓝[mandelbrotSet] z := fun z hz =>
    inter_mem (hk.localMem z hz.1 (fun e => hno (e ▸ hz.2)))
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz.2))
  have he : ∃ z ∈ K ∩ V, z ∈ frontier mandelbrotSet := by
    by_contra hf
    have hu' : IsOpen (K ∩ V) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have hh : z ∈ interior mandelbrotSet := by
        by_contra hn'
        exact hf ⟨z,hz,subset_closure (hk.subset hz.1),hn'⟩
      exact nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hh) ▸ ht z hz
    have hh : ({r}ᶜ : Set ℂ) ⊆ K ∩ V := by
      apply (SectorExterior.punctured_plane r).subset_of_closure_inter_subset hu'
        ⟨x,hn,hk.contains,hi⟩
      rintro z ⟨ha,hn'⟩
      obtain ⟨hz,hz'⟩ := closure_inter_subset_inter_closure K V ha
      have hzK := hk.compact.isClosed.closure_subset hz
      refine ⟨hzK,?_⟩
      by_contra h
      exact cut_excludes (cut_edge hb) (off_pair hu hv (hk.subset hzK) hn') h hz'
    have h₁ := tip_member hu hl
    have h₂ := (parameter_ray_coord hu one_pos).1
    exact h₂ (hk.subset (hh (show parameterRay u 1 ∈ ({r}ᶜ : Set ℂ)
      from fun e => h₂ ((show parameterRay u 1 = r from e).symm ▸ h₁))).1)
  obtain ⟨z,hz,hz'⟩ := he
  rw [← Root.closure_roots] at hz'
  obtain ⟨y,⟨R,rfl⟩,hy⟩ := ((mem_closure_iff_frequently.mp hz').and_eventually
    (eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr (ht z hz)))).exists
  have hr := hy (isClosed_mandelbrotSet.frontier_subset (root_enters_frontier R.parabolic))
  exact ⟨R,hr.1,fun e => hno (e ▸ hr.2),hr.2⟩

/-- The same pair works everywhere in the attached piece off the tip. -/
theorem TipPair.separates (hp : P ≠ cusp) (hw : WakeData α β m P.point)
    (ha : AccessMap α β m a b H A)
    (hh : Surgery.Realizes ((quadraticMap a)^[m+1]) (trapped a (m+1) U) b H)
    (d : mandelbrotSet) (h : TipPair α β m A d u v)
    (hk : AttachedPiece P x (P.onM d) K) (hn : x ≠ (P.onM d:ℂ)) :
    ∀ y ∈ P.locus, y ≠ (P.onM d:ℂ) →
      y ∉ connectedComponentIn (closedTrace u (P.onM d) ∪ closedTrace v (P.onM d))ᶜ x := by
  have hl := (lift_tip_angle hw ha hh d h.left h.angle).2
  have hq := (lift_tip_angle hw ha hh d h.right (h.equal ▸ h.angle)).2
  obtain ⟨R,hr,hr',hs⟩ := sample_in_branch hk hn (cantor_unit h.left) hl (cantor_unit h.right) hq
  rw [connectedComponentIn_eq hs]
  exact on_branch_root hp hw ha hh d h hk hr hr'

end LeanLibrary.Schleicher
