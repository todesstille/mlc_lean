module

public import LeanLibrary.ComplexDynamics.UniformChildSlope.Result

/-! Linear room for forward and backward travel near either end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConicalTravel
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

/-- The gap to every pole grows linearly, even for heights larger
than the reciprocal angle. -/
theorem clear_large (hs : LiftSeam.sector a)
    (hd : 0 < D) (hh : |v.re| + 4*(D+r) ≤ |v.im|) (hr : 0 ≤ r) :
    closedBall v r ⊆ theta a D := by
  have he (k : ℤ) : 2*(D+r) ≤ ‖v-(k:ℂ)/a‖ := by
    let x := (k:ℂ)/a
    have hu := abs_im_le_norm (v-x)
    have hl := abs_re_le_norm (v-x)
    rw [sub_im] at hu
    rw [sub_re] at hl
    have ht : |x.im| ≤ |x.re| := hs.pole_slope k
    change 2*(D+r) ≤ ‖v-x‖
    linarith [abs_sub_abs_le_abs_sub v.im x.im,abs_sub_abs_le_abs_sub x.re v.re,
      abs_sub_comm x.re v.re]
  intro y hy
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds y hd) ?_
  intro z hz hc
  obtain ⟨k,hk⟩ := mem_iUnion.mp hc
  have h := he k
  rw [← dist_eq_norm] at h
  have ht := mem_closedBall.mp hy
  rw [dist_comm] at ht
  have hu := mem_ball.mp hz
  rw [dist_comm] at hu
  linarith [dist_triangle4 v y z ((k:ℂ)/a),mem_ball.mp hk]

theorem far_room (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hw : t+w ∈ wide N) (hx : w.re ≤ 4) (ht : ‖t‖ ≤ 2*(J:ℝ)+1)
    (hh : 32*(D+R+J+m+10) ≤ |w.im|) :
    closedBall (extended h a W N (t+w)) (2*((m+J+1:ℕ):ℝ)+2) ⊆ theta a D := by
  let i := index N (t+w)
  let z := t+w-(i:ℂ)
  have hc : z ∈ AbelSeam.strip := slice_strip (index_in hw)
  have hi : (i:ℝ) ≤ 2*J+7 := by
    have h := (abs_le.mp (re_strip hc)).1
    unfold z at h
    rw [sub_re,natCast_re,add_re] at h
    linarith [Complex.re_le_norm t]
  have hz : |w.im| ≤ |z.im|+2*(J:ℝ)+1 := by
    have he := abs_add_le z.im (-t.im)
    rw [abs_neg,show z.im + -t.im = w.im by simp [z,add_comm]] at he
    linarith [abs_im_le_norm t]
  have hrough := rough p.control (p.chain hc (limit_index hn (index_le N (t+w)))).1
  let x := extended h a W N (t+w)
  have h₁ : |x.re-(R+i)| ≤ 3+|z.im|/32+(i:ℝ)/4 := hrough.x
  have h₂ : |x.im-z.im| ≤ 1+|z.im|/32+(i:ℝ)/4 := hrough.y
  have hm := p.range
  apply clear_large hm.sector (by linarith [hm.large]) _ (by positivity)
  have ht' := abs_sub_abs_le_abs_sub z.im x.im
  rw [abs_sub_comm z.im x.im] at ht'
  change |x.re| + _ ≤ |x.im|
  push_cast
  rcases le_total x.re 0 with he|he
  · rw [abs_of_nonpos he]
    linarith [(abs_le.mp h₁).1,hm.offset,hm.large,Nat.cast_nonneg (α := ℝ) J,
      Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) m]
  rw [abs_of_nonneg he]
  linarith [(abs_le.mp h₁).2,hm.offset,hm.large,Nat.cast_nonneg (α := ℝ) J,
    Nat.cast_nonneg (α := ℝ) m]

end LeanLibrary.ConicalTravel
