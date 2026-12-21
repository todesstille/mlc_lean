module

public import LeanLibrary.ComplexDynamics.BandTail.Horizontal

/-! BandTail — Tail. -/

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

theorem left_match (d : ConicalChart.Room h a U B H) (hz : z ∈ band B) (hl : 2 ≤ z.re)
    (hh : z ∈ cone H) : sheet h a U H z = U z := by
  obtain ⟨k,hk,hk'⟩ := ConicalChart.cut z
  have he := in_entry hh hk hk'
  have hn : k ≤ 0 := by
    rw [add_re,intCast_re] at hk'
    have h' : (k:ℝ) < 1 := by linarith
    have h'' : k < 1 := by exact_mod_cast h'
    omega
  have ht := ((d.overlap_shift hh he rfl).symm.forward d.strip.input
    (m := k.natAbs) (by rw [Int.natCast_natAbs,abs_of_nonpos hn])).last
  have eq : z+(k:ℂ)+k.natAbs = z := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hn,Int.cast_neg]
    ring
  exact ht.symm.trans (travel_band d.strip.normal (mapsTo_univ U _) (d.strip.inside he) hz eq).endpoint

def start (H ε : ℝ) :=
  max (cutoff+trim ε) (H+margin ε+32*(cutoff+trim ε+7)+1)

theorem tail (d : WideBand h a U B H) (he : 0 < ε) (hp : 120*‖a‖ ≤ ε)
    (hz : z ∈ band (B-trim ε)) (hl : 2 ≤ z.re) (ht : start H ε ≤ PrepetalCollar.scale z) :
    ‖U z‖ < ε := by
  by_cases hh : cutoff+trim ε ≤ z.re
  · exact horizontal d he hp hh hz.2
  have hv : start H ε ≤ |z.im| := (le_max_iff.mp ht).resolve_left
    (fun h => hh ((le_max_left ..).trans h))
  have hi := (le_max_right ..).trans hv
  have hc : z-1 ∈ CriticalUnion.high (H + margin ε) := by
    change H + margin ε + 32*(|(z-1).re|+7) < |(z-1).im|
    rw [sub_re,one_re,abs_of_nonneg (by linarith : 0 ≤ z.re-1),sub_im,one_im,sub_zero]
    linarith
  have hd := buffer hc
  rw [sub_add_cancel] at hd
  have hu : z ∈ cone H := hd (mem_closedBall_self (by positivity))
  rw [← left_match d.room (show z ∈ band B from
    ⟨hz.1,by linarith [hz.2,trim_pos ε]⟩) hl hu]
  exact small_of_step d.room.strip.input (d.room.small hu) he hp
    (step_bound d.room (by positivity) hd)

theorem late {w : ℂ} (hw : w ∈ endSet (start H ε) (B-1-trim ε)) :
    PrepetalCore.next w ∈ band (B-trim ε) ∧ 2 ≤ (PrepetalCore.next w).re ∧
      start H ε ≤ PrepetalCollar.scale (PrepetalCore.next w) := by
  have hl : 1 ≤ w.re := hw.1.1
  have hh : start H ε ≤ max w.re |w.im| := hw.2
  refine ⟨⟨shift_target hw.1.1,?_⟩,?_,?_⟩
  · rw [PrepetalCore.next,add_re,one_re];linarith [hw.1.2]
  · rw [PrepetalCore.next,add_re,one_re];linarith
  rw [PrepetalCore.next,PrepetalCollar.scale,add_re,one_re,add_im,one_im,add_zero]
  exact hh.trans (max_le_max (by linarith) le_rfl)

end LeanLibrary.BandTail
