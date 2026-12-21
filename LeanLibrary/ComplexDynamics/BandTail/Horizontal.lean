module

public import LeanLibrary.ComplexDynamics.HighSheetLimit.Result

/-! Arbitrarily small tails after a fixed extra right truncation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandTail
open LeanLibrary.HighSheetLimit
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

structure WideBand (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B H : ℝ) : Prop where
  room : ConicalChart.Room h a U B H
  far : ∀ z ∈ band B, cutoff ≤ z.re → U z ∈ localDisk

theorem wide_calibrated (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hw : 3 ≤ μ) :
    WideBand h a (T h V a s) (a⁻¹.re-C+1) (ConicalTravel.threshold d) := by
  obtain ⟨N,t,hN,b⟩ := e.data _ _ hb _ ha hn hr _ hs
  exact ⟨ConicalChart.calibrated e hb ha hn hr hs hw,
    fun _ hz hc => (far_small b.setup.transport hz (.inl hc)).initial⟩

def trim (ε : ℝ) := 16/ε^2+2

theorem trim_pos (ε : ℝ) : 0 < trim ε := by unfold trim;positivity

theorem horizontal (d : WideBand h a U B H) (he : 0 < ε)
    (hp : 120*‖a‖ ≤ ε) (hl : cutoff+trim ε ≤ z.re) (hu : z.re ≤ B-trim ε) :
    ‖U z‖ < ε := by
  let r := 16/ε^2
  have hr : 0 < r := by unfold r; positivity
  have hz : ∀ w ∈ closedBall z (r+1), w ∈ band B ∧ cutoff ≤ w.re := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    have hh := abs_le.mp ((abs_re_le_norm _).trans hw)
    rw [sub_re] at hh
    change cutoff+(r+2) ≤ z.re at hl
    change z.re ≤ B-(r+2) at hu
    have hc : cutoff ≤ w.re := by linarith
    refine ⟨⟨?_,by linarith⟩,hc⟩
    exact le_trans (show (1:ℝ) ≤ cutoff by norm_num [cutoff]) hc
  have hb : ∀ w ∈ closedBall z 1, w ∈ band B ∧ cutoff ≤ w.re :=
    fun w hw => hz w (closedBall_subset_closedBall (by linarith) hw)
  have hx : z ∈ closedBall z 1 := mem_closedBall_self (by norm_num)
  have hy : z+1 ∈ closedBall z 1 := by simp [mem_closedBall,dist_eq_norm]
  have hu' := d.room.strip.normal
  apply small_of_step d.room.strip.input (d.far z (hb _ hx).1 (hb _ hx).2) he hp
  rw [(hu'.abel _ (hb _ hx).1 _ (hb _ hy).1).mpr rfl]
  have hd (w : ℂ) (hw : w ∈ closedBall z 1) : ‖deriv U w‖ ≤ 1/r := by
    have hh (y : ℂ) (h : y ∈ closedBall w r) := hz y
      (mem_closedBall.mpr ((dist_triangle y w z).trans (add_le_add (mem_closedBall.mp h)
        (mem_closedBall.mp hw))))
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · exact hu'.analytic.differentiableOn.diffContOnCl_ball (fun y hy => (hh _ hy).1)
    intro y h
    obtain ⟨ha,hb'⟩ := hh _ (sphere_subset_closedBall h)
    have hs := d.far y ha hb'
    rw [localDisk,mem_ball,dist_zero_right,QuantitativeInverse.radius] at hs
    linarith
  simpa only [add_sub_cancel_left,norm_one,mul_one] using
    (convex_closedBall z 1).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hu'.analytic x (hb _ hx).1).differentiableAt) hd hx hy

end LeanLibrary.BandTail
