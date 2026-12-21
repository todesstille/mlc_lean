module

public import LeanLibrary.ComplexDynamics.TunedRayProximity.Mirror

/-! TunedRayProximity — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayProximity

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

theorem vertex_access (hm : 1 < m) (hu : u ∈ parameterAccess (plane m 0)) :
    ∃ t ∈ ({firstAngle m,2*firstAngle m} : Set ℝ), direction t = u := by
  rw [root_access (TruncatedWake.primary hm)] at hu
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with rfl|rfl
  · exact ⟨_,mem_insert _ _,rfl⟩
  exact ⟨_,mem_insert_of_mem _ (mem_singleton _),rfl⟩

theorem signs (hm : 1 < m) (g : Q ≠ cusp)
    (hq : Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) :
    ∃ b : Bool, ∀ j i, i < m-2 → bit g j i = b := by
  rcases hq with hq|hq
  · refine ⟨false,?_⟩
    intro j i hi
    have hu := ray_mem g j
    rw [hq] at hu
    obtain ⟨a,ha,he⟩ := vertex_access hm hu
    rw [bit,← he]
    exact small_bit hi ha
  refine ⟨true,?_⟩
  intro j i hi
  have hu := access_reflect (ray_mem g j)
  rw [hq,conj_conj] at hu
  obtain ⟨a,ha,he⟩ := vertex_access hm hu
  have hh := RayClock.exact_steps (by omega) (RayClock.exact_sides hm ha) i
  have hn : squareIter i (direction a) ≠ 1 := by
    intro h
    apply hh.2 1 one_pos hm
    rw [h];simp [squareIter]
  have hg := conj_bit hh.1.1 hn (small_bit hi ha)
  rw [he] at hg
  simpa [bit,squareIter] using hg

theorem tuned_access (h : P ≠ cusp) (hu : u ∈ parameterAccess P.point) :
    ∃ j, ray h j = u := by
  rw [root_access (frame h).wake] at hu
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with rfl|rfl
  · exact ⟨false,rfl⟩
  exact ⟨true,rfl⟩

/-- Both child angles are close to the same parent angle in turns,
without a reduction modulo one. The parent is arbitrary. -/
theorem proximity (h : P ≠ cusp) (g : Q ≠ cusp)
    (hm : 1 < m) (hq : Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) :
    ∃ u ∈ parameterAccess P.point, ∀ t ∈ Ico (0:ℝ) 1, direction t = u →
      ∀ s ∈ Ico (0:ℝ) 1, direction s ∈ parameterAccess (P.tune Q).point →
        dist s t < 1 / 2^(P.time*(m-2)) := by
  obtain ⟨b,hb⟩ := signs hm g hq
  refine ⟨_,ray_mem h b,?_⟩
  intro t ht ht' s hs hs'
  obtain ⟨j,hj⟩ := tuned_access (nonunit_tune h Q) hs'
  exact common_prefix h g (hb j) hs ht hj.symm ht'

end LeanLibrary.TunedRayProximity
