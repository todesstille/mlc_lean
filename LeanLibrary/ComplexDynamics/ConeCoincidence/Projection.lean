module

public import LeanLibrary.ComplexDynamics.ConeCoincidence.Shift

/-! ConeCoincidence — Projection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ConeCoincidence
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

theorem projected_bound (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hv : theta a D ⊆ liftDomain h a)
    (d : Transport h Z a t (LiftPassage.projected h a W N) U N (J+1) B ε)
    (ht : ‖t‖ ≤ 2*(J:ℝ)+1) (hx : x ∈ band B) (hy : y ∈ band B) (hr : x.re ≤ 4)
    (hh : ConicalTravel.height D R J + 32*k.natAbs ≤ |x.im|) (hy' : cutoff ≤ |y.im|)
    (hs : Shift h a k (U x) (U y)) :
    let v := extended h a W N (t+x) - extended h a W N (t+y)
    |v.im| ≤ |v.re| + 4*(k.natAbs:ℝ) := by
  have hh' := p.range
  unfold ConicalTravel.height cutoff at hh
  have hx' : cutoff ≤ |x.im| := by
    unfold cutoff
    linarith [hh'.large,hh'.offset,Nat.cast_nonneg (α := ℝ) J,Nat.cast_nonneg (α := ℝ) k.natAbs]
  have h₁ := far_small d hx (.inr hx')
  have h₂ := far_small d hy (.inr hy')
  rw [add_comm x t] at h₁
  rw [add_comm y t] at h₂
  have he := ((of_trip h₁).symm.trans hs).trans (of_trip h₂)
  rw [show -(↑(J+1):ℤ)+k+↑(J+1) = k by ring] at he
  refine deck_bound p hv ?_ (p.wide_inside hn (d.inside _ hy)) he
  refine (closedBall_subset_closedBall ?_).trans (far_room (m := k.natAbs)
    p hn (d.inside _ hx) hr ht (by linarith))
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) J]

theorem short_chord (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (ht : ‖t‖ ≤ 2*(J:ℝ)+1)
    (hx : t+x ∈ wide N) (hy : t+y ∈ wide N) (hr : x.re ≤ 4) (hs : y.re ≤ 4) :
    ‖(extended h a W N (t+x) - extended h a W N (t+y)) - (x-y)‖ ≤
      J+5+|x.im-y.im|/32 := by
  have hi {z : ℂ} (hz : t+z ∈ wide N) (hu : z.re ≤ 4) :
      (index N (t+z):ℝ) ≤ 2*J+7 := by
    have hh := abs_le.mp (LiftSeam.re_strip (slice_strip (index_in hz)))
    simp only [sub_re,add_re,natCast_re] at hh
    linarith [le_abs_self t.re,abs_re_le_norm t]
  have hc := PassageChord.compare p hp hn hx hy
  rw [add_sub_add_left_eq_sub,add_im,add_im,add_sub_add_left_eq_sub] at hc
  linarith [hi hx hr,hi hy hs,
    mul_le_mul_of_nonneg_right p.control.start.slope (show 0 ≤ 4+|x.im-y.im| by positivity)]

end LeanLibrary.ConeCoincidence
