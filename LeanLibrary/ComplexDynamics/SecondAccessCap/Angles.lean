module

public import LeanLibrary.ComplexDynamics.TunedRayProximity.Result

/-! Top cross sections at the second satellite scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondAccessCap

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

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

theorem lifts (hw : WakeData a d n c) :
    ∃ r : ℤ, ∀ y ∈ Icc a d, y+(r:ℝ) ∈ Ico (0:ℝ) 1 := by
  have hh : d < (↑⌊a⌋:ℝ)+1 := by
    by_contra! h
    apply zero_off_arc hw (show (↑(⌊a⌋+1 : ℤ):ℝ) ∈ Icc a d by
      push_cast;exact ⟨(Int.lt_floor_add_one a).le,h⟩)
    exact RationalLanding.direction_integer _
  refine ⟨-⌊a⌋,?_⟩
  intro y hy
  rw [Int.cast_neg]
  exact ⟨by linarith [hy.1,Int.floor_le a],by linarith [hy.2]⟩

theorem interior (hw : WakeData a d n c)
    (hu : ∀ s ∈ Ico (0:ℝ) 1, direction s ∈ parameterAccess c → dist s t < H)
    (hs : s ∈ Icc a d) :
    ∃ x, direction x = direction s ∧ |x-t| < H := by
  obtain ⟨r,hr⟩ := lifts hw
  have ha := hu _ (hr a (left_mem_Icc.mpr (hs.1.trans hs.2)))
    (by rw [ExteriorSector.direction_periodic,root_access hw];simp)
  have hd := hu _ (hr d (right_mem_Icc.mpr (hs.1.trans hs.2)))
    (by rw [ExteriorSector.direction_periodic,root_access hw];simp)
  rw [Real.dist_eq,abs_lt] at ha hd
  refine ⟨_,ExteriorSector.direction_periodic s r,abs_lt.mpr ?_⟩
  constructor <;> linarith [hs.1,hs.2]

theorem edge_unit (hq : 1 < q) (ht : t ∈ ({firstAngle q,2*firstAngle q} : Set ℝ)) :
    t ∈ Ico (0:ℝ) 1 := by
  have he : 4 ≤ (2:ℝ)^q := by
    have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ q by omega)
    norm_num at hb
    exact hb
  have hg : 0 < (2:ℝ)^q - 1 := by linarith
  have hf : 0 < firstAngle q := by unfold firstAngle;positivity
  have hh : 2*firstAngle q < 1 := by
    rw [firstAngle,← mul_div_assoc,div_lt_one hg];linarith
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl <;> constructor <;> linarith

theorem primary_time (hq : 1 < q) (hp : P.point = plane q 0) : P.time = q := by
  cases q with
  | zero => omega
  | succ q =>
    have hh := PrimaryRayTails.formal (show 0 < q by omega)
    rw [PrimaryRayTails.root_eq] at hh
    exact congrArg Root.time (show P = ⟨plane (q+1) 0,q+1,hh⟩ from point_injective hp)

theorem angles (hq : 1 < q) (hp : P.point = plane q 0)
    (hm : 1 < m) (g : Q ≠ cusp) (hq' : Q.point = plane m 0 ∨ Q.point = conj (plane m 0))
    (hw : WakeData a d n (P.tune Q).point) :
    ∃ b ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∀ s ∈ Icc a d,
      ∃ x, direction x = direction s ∧ |x-b| < 1 / 2^(q*(m-2)) := by
  have he := primary_time hq hp
  have h : P ≠ cusp := Root.nontrivial.mp (by rwa [he])
  obtain ⟨u,hu,hh⟩ := proximity h g hm hq'
  rw [hp] at hu
  obtain ⟨b,hb,hb'⟩ := vertex_access hq hu
  rw [he] at hh
  exact ⟨b,hb,fun s => interior hw (hh b (edge_unit hq hb) hb')⟩

end LeanLibrary.SecondAccessCap
