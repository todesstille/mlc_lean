module

public import LeanLibrary.ComplexDynamics.HornExterior.Branch

/-! HornExterior — Window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornExterior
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

/-- A direct evaluation of the horn on ordinary sections. K controls
both distances to the ends of the strip and the time outside it. -/
def Window (h : ℂ → ℂ) (a s : ℂ) (U : ℂ → ℂ) (B K : ℝ) (x y : ℂ) :=
  ∃ (z w : ℂ) (n : ℕ), z ∈ band B ∧ w ∈ band B ∧ B-K ≤ z.re ∧ w.re ≤ K ∧
    (n:ℝ) ≤ K ∧ liftPoint s z = x ∧ liftPoint s w = y ∧
      (twist h (turn a))^[n] (U z) = U w

theorem finish_ordered (d : NormalizedTransit.Normalized h a B U) (hs : Sign s)
    (hy : y ∈ band B) (hw : w ∈ band B) (hu : y.re ≤ K)
    (hb : 3*K ≤ B) (hn : (n:ℝ) ≤ 2*K) (hm : m ≤ n)
    (he : (twist h (turn a))^[m] x = U y)
    (hg : (twist h (turn a))^[n] x = U w) : liftPoint s y = liftPoint s w := by
  have ht : y+((n-m:ℕ):ℂ) ∈ band B := by
    refine ⟨?_,?_⟩
    · change 1 ≤ _
      rw [add_re,natCast_re]
      linarith [show 1 ≤ y.re from hy.1,Nat.cast_nonneg (α := ℝ) (n-m)]
    rw [add_re,natCast_re,Nat.cast_sub hm]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hh := (travel_band d (mapsTo_univ U _) hy ht rfl).endpoint
  rw [← he,← iterate_add_apply,Nat.sub_add_cancel hm,hg] at hh
  rw [d.univalent hw ht hh]
  simpa only [Int.cast_natCast] using (PhysicalBand.translated hs y ((n-m:ℕ):ℤ)).symm

theorem ordered (d : NormalizedTransit.Normalized h a B U) (hs : Sign s)
    (hx : x ∈ band B) (hy : y ∈ band B) (hz : z ∈ band B) (hw : w ∈ band B)
    (hl : B-K ≤ x.re) (hu : y.re ≤ K) (hv : w.re ≤ K)
    (hb : 3*K ≤ B) (hm : (m:ℝ) ≤ K) (hn : (n:ℝ) ≤ K) (hj : x = z-(J:ℂ))
    (he : (twist h (turn a))^[m] (U x) = U y)
    (hg : (twist h (turn a))^[n] (U z) = U w) : liftPoint s y = liftPoint s w := by
  have ht := (travel_band d (mapsTo_univ U _) hx hz (sub_eq_iff_eq_add.mp hj.symm).symm).endpoint
  have hh : (twist h (turn a))^[n+J] (U x) = U w := by rw [iterate_add_apply,ht,hg]
  have h₁ : ((n+J:ℕ):ℝ) ≤ 2*K := by
    rw [Nat.cast_add]
    have h₂ := congrArg Complex.re hj
    rw [sub_re,natCast_re] at h₂
    linarith [hz.2]
  rcases le_total m (n+J) with h|h
  · exact finish_ordered d hs hy hw hu hb h₁ h he hh
  exact (finish_ordered d hs hw hy hv hb (by linarith [Nat.cast_nonneg (α := ℝ) m]) h hh he).symm

theorem unique (d : NormalizedTransit.Normalized h a B U) (hs : Sign s) (hb : 3*K ≤ B)
    (p : Window h a s U B K x y) (q : Window h a s U B K x w) : y = w := by
  obtain ⟨a₁,b₁,m,ha,hb',hl,hu,hm,hx,rfl,he⟩ := p
  obtain ⟨a₂,b₂,n,hc,hd,hl',hv,hn,hx',rfl,hg⟩ := q
  have ht : cylinder s a₁ = cylinder s a₂ :=
    mul_left_cancel₀ (by norm_num [criticalValue] : criticalValue ≠ 0) (hx.trans hx'.symm)
  rcases (AlignedReturn.cylinder_eq hs).mp ht with ⟨j,hj⟩|⟨j,hj⟩
  · exact ordered d hs ha hb' hc hd hl hu hv hb hm hn hj he hg
  exact (ordered d hs hc hd ha hb' hl' hv hu hb hn hm hj hg he).symm

end LeanLibrary.HornExterior
