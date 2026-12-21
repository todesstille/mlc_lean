module

public import LeanLibrary.ComplexDynamics.ChildLift.Result

/-! Physical child charts with exact time on the entire inner band. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildOverlap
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

theorem omits (L : Lift s A Y Z) (hi : InjOn Y A) (hz : z ∈ A) :
    Z z + 1 ∉ Z '' A := by
  rintro ⟨x,hx,he⟩
  have hc : cylinder s (Z x) = cylinder s (Z z) :=
    (AlignedReturn.cylinder_eq L.sign).mpr (Or.inr ⟨1,by simp [he]⟩)
  have he' : x = z := hi hx hz (by rw [← L.projects x hx,← L.projects z hz,liftPoint,hc];rfl)
  subst x
  exact one_ne_zero (show (1:ℂ) = 0 from add_left_cancel (he.symm.trans (add_zero _).symm))

theorem derivative (L : Lift s A Y Z) (hi : InjOn Y A) (ha : AnalyticOn ℂ Z A)
    (hr : 0 < R) (hd : ball z R ⊆ A) : R * ‖deriv Z z‖ ≤ 4 := by
  have hf : CriticalTransit.Disk Z z R :=
    ⟨hr,fun _ hx => ha.analyticAt (mem_of_superset (isOpen_ball.mem_nhds hx) hd),
      (lift_inj L hi).mono hd⟩
  by_contra! h
  exact omits L hi (hd (mem_ball_self hr)) (Set.image_mono hd
    (MovingMark.disk_cover hf (x := Z z+1) (by rw [add_sub_cancel_left,norm_one];linarith)))

def coreBand (P R : ℝ) := {z : ℂ | 1 + R ≤ z.re ∧ z.re ≤ P - R}

theorem thick (hz : z ∈ coreBand P R) : ball z R ⊆ band P := by
  intro x hx
  have he := (abs_re_le_norm (x-z)).trans_lt (show ‖x-z‖ < R by rwa [← dist_eq_norm])
  rw [sub_re] at he
  change 1 ≤ x.re ∧ x.re ≤ P
  constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2,hz.1,hz.2]

theorem chord (L : Lift s (band P) Y Z) (hi : InjOn Y (band P))
    (ha : AnalyticOn ℂ Z (band P)) (hr : 0 < R)
    (hz : z ∈ coreBand P R) (hx : x ∈ coreBand P R) :
    ‖Z x-Z z‖ ≤ 4/R * ‖x-z‖ := by
  have hc : Convex ℝ (coreBand P R) :=
    (convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)
  apply hc.norm_image_sub_le_of_norm_deriv_le _ _ hz hx
  · intro y hy
    exact (ha.analyticAt (mem_of_superset (ball_mem_nhds y hr) (thick hy))).differentiableAt
  intro y hy
  rw [le_div_iff₀ hr,mul_comm]
  exact derivative L hi ha hr (thick hy)

end LeanLibrary.ChildOverlap
