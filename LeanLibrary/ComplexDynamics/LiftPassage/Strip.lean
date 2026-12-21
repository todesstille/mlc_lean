module

public import LeanLibrary.ComplexDynamics.LiftPassage.Compatibility

/-! A long strip with exact orbit marking in both directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {i j N : ℕ}

def wide (N : ℕ) : Set ℂ := {z | -(1/32) < z.re ∧ z.re < N+1+1/32}

def index (N : ℕ) (z : ℂ) := min N ⌊z.re⌋₊

def extended (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (N : ℕ) (z : ℂ) :=
  path h a W (z-index N z) (index N z)

def projected (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (N : ℕ) :=
  tau a (fixedPt h a) ∘ extended h a W N

theorem wide_open (N : ℕ) : IsOpen (wide N) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem index_le (N : ℕ) (z : ℂ) : index N z ≤ N := min_le_left _ _

theorem index_in (hz : z ∈ wide N) : z-index N z ∈ slice := by
  obtain ⟨hl,hu⟩ := hz
  simp only [slice,mem_ofPred_eq,sub_re,natCast_re]
  by_cases hn : z.re < 0
  · rw [index,Nat.floor_eq_zero.mpr (by linarith),min_zero,Nat.cast_zero]
    constructor <;> linarith
  have he := Nat.floor_le (not_lt.mp hn)
  have ht := Nat.lt_floor_add_one z.re
  unfold index
  rcases le_total N ⌊z.re⌋₊ with hr|hr
  · rw [min_eq_left hr]
    constructor <;> linarith [(Nat.cast_le (α := ℝ)).mpr hr]
  · rw [min_eq_right hr]; constructor <;> linarith

theorem patch_wide (hi : i ≤ N) (hz : z-i ∈ slice) : z ∈ wide N := by
  obtain ⟨hl,hu⟩ := hz
  rw [sub_re,natCast_re] at hl hu
  constructor <;> linarith [(Nat.cast_le (α := ℝ)).mpr hi,Nat.cast_nonneg (α := ℝ) i]

theorem limit_index (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hi : i ≤ N) :
    (i:ℝ)+reserve R D ≤ a⁻¹.re := by linarith [(Nat.cast_le (α := ℝ)).mpr hi]

theorem Passage.patch (p : Passage h a D R ρ W) (hi : i ≤ N) (hz : z-i ∈ slice) :
    extended h a W N z = path h a W (z-i) i :=
  compatible p.control.start.chart (index_in (patch_wide hi hz)) hz (by simp)

theorem Passage.wide_analytic (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) :
    AnalyticOnNhd ℂ (extended h a W N) (wide N) := by
  intro z hz
  let i := index N z
  have hi : i ≤ N := index_le _ _
  have hx : z-i ∈ slice := index_in hz
  have ha := p.analytic (limit_index hn hi) _ (slice_strip hx)
  have hs : AnalyticAt ℂ (fun w : ℂ => w-i) z := analyticAt_id.sub analyticAt_const
  refine (ha.comp (f := fun w : ℂ => w-i) hs).congr ?_
  filter_upwards [hs.continuousAt (slice_open.mem_nhds hx)] with w hw
  exact (p.patch hi hw).symm

theorem Passage.wide_inside (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) :
    MapsTo (extended h a W N) (wide N) (theta a D) :=
  fun _ hz => p.inside (slice_strip (index_in hz)) (limit_index hn (index_le _ _))

theorem Passage.wide_unique (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) :
    InjOn (projected h a W N) (wide N) := by
  intro z hz w hw he
  simpa only [sub_add_cancel] using p.unique (index_in hz) (index_in hw)
    (limit_index hn (index_le N z)) (limit_index hn (index_le N w)) he

theorem Passage.wide_equation (p : Passage h a D R ρ W) (hn : (N:ℝ)+1+reserve R D ≤ a⁻¹.re)
    (hz : z ∈ wide N) (hw : w ∈ wide N) :
    twist h (turn a) (projected h a W N z) = projected h a W N w ↔ z+1 = w := by
  have ht : (N:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
  have hi := limit_index ht (index_le N z)
  have hj := limit_index ht (index_le N w)
  have hn' : ((↑(index N z+1)):ℝ)+reserve R D ≤ a⁻¹.re := by
    push_cast
    linarith [(Nat.cast_le (α := ℝ)).mpr (index_le N z)]
  have he : z-index N z+((↑(index N z+1)):ℂ) = z+1 := by push_cast; ring
  change twist h (turn a) (tau a (fixedPt h a) (extended h a W N z)) = _ ↔ _
  rw [← p.lift.equation _ (p.wide_inside ht hz),extended,← path_step]
  constructor
  · intro hx
    have hu := p.unique (index_in hz) (index_in hw) hn' hj hx
    rwa [he,sub_add_cancel] at hu
  · intro hx
    exact congrArg (tau a (fixedPt h a)) (compatible p.control.start.chart
      (index_in hz) (index_in hw) (i := index N z+1) (j := index N w)
      (by rw [he,sub_add_cancel,hx]))

theorem Passage.wide_lift (p : Passage h a D R ρ W) (hz : z ∈ wide N) (hw : z+1 ∈ wide N) :
    extended h a W N (z+1) = liftMap h a (extended h a W N z) := by
  rw [extended,extended,← path_step]
  exact compatible p.control.start.chart (index_in hw) (index_in hz)
    (by push_cast; ring)

end LeanLibrary.LiftPassage
