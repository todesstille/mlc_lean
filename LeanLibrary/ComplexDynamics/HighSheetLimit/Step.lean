module

public import LeanLibrary.ComplexDynamics.HornEntrance.Result

/-! Uniform smallness deep inside the continued parent cone. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
open LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

theorem step_bound (d : ConicalChart.Room h a U B H) (hr : 0 < r)
    (hz : closedBall z (r+1) ⊆ cone H) :
    ‖twist h (turn a) (sheet h a U H z) - sheet h a U H z‖ ≤ 1/r := by
  have hp : closedBall z 1 ⊆ cone H :=
    (closedBall_subset_closedBall (by linarith)).trans hz
  have hx : z ∈ closedBall z 1 := mem_closedBall_self (by norm_num)
  have hy : z+1 ∈ closedBall z 1 := by simp [mem_closedBall,dist_eq_norm]
  have he := ((d.translate (hp hx) (hp hy) (k := 1) (by simp)).forward
    d.strip.input (m := 1) (by simp)).last
  rw [iterate_one] at he
  rw [he]
  have hd (w : ℂ) (hw : w ∈ closedBall z 1) : ‖deriv (sheet h a U H) w‖ ≤ 1/r := by
    have hh : closedBall w r ⊆ cone H := by
      intro y h
      exact hz (mem_closedBall.mpr ((dist_triangle y w z).trans
        (add_le_add (mem_closedBall.mp h) (mem_closedBall.mp hw))))
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · exact (d.regular.mono hh).differentiableOn.diffContOnCl_ball (Subset.rfl)
    intro y h
    have hs := d.small (hh (sphere_subset_closedBall h))
    rw [localDisk,mem_ball,dist_zero_right,QuantitativeInverse.radius] at hs
    linarith
  simpa using (convex_closedBall z 1).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (d.regular x (hp hx)).differentiableAt) hd hx hy

theorem small_of_step (i : Input h a) (hx : x ∈ localDisk) (he : 0 < ε)
    (hp : 120*‖a‖ ≤ ε) (hs : ‖twist h (turn a) x-x‖ ≤ 1/(16/ε^2)) : ‖x‖ < ε := by
  by_contra! hh
  have ht := norm_sub_norm_le x (fixedPt h a)
  have hu : ε/2 ≤ ‖x-fixedPt h a‖ := by linarith [i.upper]
  have hc := (LeanLibrary.FixedPointFactor.cofactor_bounds i.base i.window_mem hx).1
  rw [LeanLibrary.FixedPointFactor.factorization i.base i.window_mem,add_sub_cancel_left,
    norm_mul,norm_mul,show sigma h (turn a) = fixedPt h a from rfl,one_div,inv_div] at hs
  have hl := mul_le_mul (mul_le_mul hh hu (by positivity) (norm_nonneg _)) hc
    (by norm_num) (by positivity)
  nlinarith [sq_pos_of_pos he]

end LeanLibrary.HighSheetLimit
