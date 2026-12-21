module

public import LeanLibrary.ComplexDynamics.SatelliteNesting.Levels

/-!
# The components containing the roots
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.CharacteristicGap LeanLibrary.ChildInWake
open LeanLibrary.DecreasingContinua LeanLibrary.DynamicalRays LeanLibrary.GapParameters
open LeanLibrary.InfiniteSatelliteMarks LeanLibrary.MarkedWake LeanLibrary.ParabolicRoots
open LeanLibrary.ReturnLocus LeanLibrary.SatelliteSimplicity LeanLibrary.SatelliteTower
open LeanLibrary.SimplePhases LeanLibrary.TowerCriticalVisits

variable {c r : ℂ} {m : ℕ} {a b : ℝ} {K J : Set ℂ}
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}

open LeanLibrary.CharacteristicPair LeanLibrary.PeriodicParameterPair
open LeanLibrary.PrimaryRayPeriod LeanLibrary.ParabolicAccessPeriod LeanLibrary.WindowFrontier
open LeanLibrary.MilnorUniformization LeanLibrary.FiniteExceptions
open LeanLibrary.DividingFixedPoint LeanLibrary.ClosedRay LeanLibrary.ExternalEscape

/-- The wake witness need not have been supplied at the root. Both angles
belong to the characteristic pair of the parabolic parameter. -/
theorem root_portrait (h : WakeData a b m r) :
    Parabolic (m+1) r ∧ ∃ x, CharacteristicGap r (seriesAt r) x a b m := by
  obtain ⟨d,v,g,hg,_⟩ := h.witness
  have he : exactDirection (m+1) (direction a) := by
    refine ⟨period_of_return hg.leftReturn,fun j hj hl => ?_⟩
    rw [← angle_power]
    exact hg.first j hj (by omega)
  have hn : 1 < m+1 := by
    by_contra! hle
    have hh : m+1 = 1 := by omega
    have hu := he.1
    have hv := period_of_return hg.rightReturn
    rw [hh] at hu hv
    exact arc_end_distinct hg.lower hg.upper
      ((one_direction.2 _ hu.1 (by simpa [squareIter] using hu.2)).trans
        (one_direction.2 _ hv.1 (by simpa [squareIter] using hv.2)).symm)
  have hr := parameter_ray_formal (Nat.succ_pos m) he h.left
  obtain ⟨x,s,t,_,_,hp,_,hh⟩ := characteristic_pair hr hn
  have hf : ∀ u ∈ parameterAccess r, RayEnd r (seriesAt r) u x := by
    rw [hh]
    intro u hu
    rcases hu with hu | hu
    · exact (show u = direction s from hu).symm ▸ hp.landing.left
    · exact (show u = direction t from hu).symm ▸ hp.landing.right
  refine ⟨hr,x,⟨hp.landing.parameter,hp.landing.orbit,hp.landing.nonzero,?_,?_⟩,
    hg.lower,hg.upper,hg.leftReturn,hg.rightReturn,hg.first,hg.gap,hg.minimal⟩
  · exact hf _ ⟨h.left,_,Nat.succ_pos m,he.1⟩
  · exact hf _ ⟨h.right,_,Nat.succ_pos m,period_of_return hg.rightReturn⟩

def rootComponent (a b : ℝ) (m : ℕ) (r : ℂ) :=
  connectedComponentIn (returnLocus a b m r) r

theorem central_component (h : WakeData a b m r) :
    ∃ J, IsRoot (m+1) J r ∧ closure J ⊆ rootComponent a b m r := by
  obtain ⟨hp,x,hg⟩ := root_portrait h
  obtain ⟨J,hJ,_⟩ := unique_root_component hp
  exact ⟨J,hJ,(child_properties hJ).1.closure.subset_connectedComponentIn
    hJ.2.1.1 (component_capture hJ h hg)⟩

theorem compact_component (hk : IsCompact K) (c : ℂ) :
    IsCompact (connectedComponentIn K c) := by
  by_cases hc : c ∈ K
  · have hs : closure (connectedComponentIn K c) ⊆ K :=
      closure_minimal (connectedComponentIn_subset _ _) hk.isClosed
    have he : closure (connectedComponentIn K c) ⊆ connectedComponentIn K c :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hc)) hs
    exact hk.of_isClosed_subset (isClosed_of_closure_subset he) (connectedComponentIn_subset _ _)
  · rw [connectedComponentIn_eq_empty hc]; exact isCompact_empty

theorem component_size (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : ℝ} {m : ℕ} {r : ℂ}, WakeData a b m r →
      m ≤ N → δ ≤ diam (rootComponent a b m r) := by
  let T := ⋃ k ∈ Iic N, {J : Set ℂ | IsComponent (k+1) J}
  have ht : T.Finite := (finite_Iic N).biUnion fun k _ => finite_components (Nat.succ_pos k)
  rcases T.eq_empty_or_nonempty with he | he
  · refine ⟨1,one_pos,?_⟩
    intro a b m r h hm
    obtain ⟨J,hJ,_⟩ := central_component h
    have hi : J ∈ T := mem_iUnion₂.mpr ⟨m,hm,hJ.1⟩
    exact (he ▸ hi : J ∈ (∅ : Set (Set ℂ))).elim
  obtain ⟨J,hJ,hmin⟩ := Set.exists_min_image T (fun L => diam (closure L)) ht he
  refine ⟨diam (closure J),?_,?_⟩
  · obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hJ
    obtain ⟨r,hr,_⟩ := unique_root (show IsComponent (k+1) J from hk)
    obtain ⟨_,_,hn,hi⟩ := child_properties hr
    obtain ⟨d,hd,hd'⟩ := hr.1
    have hz : d ∈ J := by rw [hd']; exact mem_connectedComponentIn hd
    exact diam_pos ⟨r,hr.2.1.1,d,subset_closure hz,ne_of_mem_of_not_mem hz hn |>.symm⟩
      (isCompact_mandelbrotSet.isBounded.subset hi)
  · intro a b m r h hm
    obtain ⟨L,hL,hc⟩ := central_component h
    exact (hmin L (mem_iUnion₂.mpr ⟨m,hm,hL.1⟩)).trans
      (diam_mono hc (compact_component (return_locus_compact h).1 r).isBounded)

def central (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :=
  rootComponent (S i).a (S i).b (S i).m (roots i)

theorem central_hit (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    closure (H (i+1)) ⊆ central S i :=
  (child_properties (S i).data.root).1.closure.subset_connectedComponentIn
    (S i).data.root.2.1.1 (level_capture S i)

theorem central_nesting (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) : Antitone (central S) := by
  apply antitone_nat_of_succ_le
  intro i
  have ht : roots (i+1) ∈ connectedComponentIn (levelLocus S i) (roots i) :=
    central_hit S i (h.attaches (i+1)).2.1.1
  change connectedComponentIn (levelLocus S (i+1)) (roots (i+1)) ⊆
    connectedComponentIn (levelLocus S i) (roots i)
  rw [connectedComponentIn_eq ht]
  exact connectedComponentIn_mono _ (level_step h S i)

theorem central_compact (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    IsCompact (central S i) :=
  compact_component (return_locus_compact (S i).data.wake).1 _

theorem central_connected (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) :
    IsConnected (central S i) :=
  isConnected_connectedComponentIn_iff.mpr (return_locus_compact (S i).data.wake).2.2

theorem central_limit (h : SatelliteChain p H θ roots)
    (S : ∀ i, LevelSector p H θ roots i) :
    IsCompact (⋂ i, central S i) ∧ IsConnected (⋂ i, central S i) ∧
      ∀ c ∈ ⋂ i, central S i, c ∈ wakeLimit S ∧ ∀ i, SimplyRenormalizable (p (i+1)) c := by
  refine ⟨(central_compact S 0).of_isClosed_subset
    (nested_closed (central_compact S)) (iInter_subset _ 0),
    decreasing_continua (central_nesting h S) (central_compact S) (central_connected S),?_⟩
  intro c hc
  have ht : ∀ i, c ∈ levelLocus S i :=
    fun i => connectedComponentIn_subset _ _ (mem_iInter.mp hc i)
  exact ⟨all_in_wakes S ht,tower_simply_renormalizable h S ht⟩

end LeanLibrary.SatelliteNesting
