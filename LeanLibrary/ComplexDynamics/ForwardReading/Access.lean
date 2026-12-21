module

public import LeanLibrary.ComplexDynamics.ReflectedPhysicalLimit.Result

/-! Fixed forward access for the attracting projection, Kapiamba 4.13(5). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ForwardReading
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

theorem finish (h₁ : Motion f V k x y) (ht : Travel f V n y w)
    (he : (n:ℤ)+k = (m:ℤ)) : Travel f V m x w := by
  rcases h₁ with ⟨j,hj,hf⟩|⟨j,hj,hf⟩
  · rw [show m = j+n by omega]
    exact CylinderGerm.travel_add hf ht
  refine ⟨?_,(remove_start (m := m) ht hf (by omega)).path⟩
  rw [← hf.endpoint,← iterate_add_apply,show m+j = n by omega,ht.endpoint]

/-- At fixed logarithmic positions one can use only forward iterates, with
a common m on any set with bounded real part. -/
theorem forward (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hz : z ∈ CriticalUnion.cover H)
    (hl : 3 ≤ (z+1+m).re) (hu : (z+1+m).re ≤ B) :
    Travel (twist h (turn a)) (PetalExtension.source V a)
      m (CriticalUnion.joint h a G U H z) (U (z+1+m)) := by
  obtain ⟨k,hk,_,hr,hp⟩ := section_cut d c p hz
  have hn : k ≤ (m:ℤ)+1 := by
    have hh := hr.trans hl
    simp only [add_re,intCast_re,one_re,natCast_re] at hh
    exact_mod_cast (show (k:ℝ) ≤ (m:ℝ)+1 by linarith)
  obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
  have he : z+k+j = z+1+m := by
    have hj' : (m:ℂ)+1-(k:ℂ) = j := by exact_mod_cast hj
    rw [← hj']
    ring
  exact finish hp (travel_band c.toNormalized (within_source c.toNormalized p.based)
    hk (show z+1+m ∈ band B from ⟨le_trans (by norm_num : (1:ℝ) ≤ 3) hl,hu⟩) he) (by omega)

def rho (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B : ℝ) (m : ℕ) (x : ℂ) :=
  invFunOn U (band B) ((twist h (turn a))^[m] x) - (m:ℂ)

theorem read (d : ConicalChart.Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hz : z ∈ CriticalUnion.cover H)
    (hl : 3 ≤ (z+1+m).re) (hu : (z+1+m).re ≤ B) :
    rho h a U B m (CriticalUnion.joint h a G U H z) = z+1 := by
  have ht := forward d c p hz hl hu
  have hb : z+1+m ∈ band B := ⟨le_trans (by norm_num : (1:ℝ) ≤ 3) hl,hu⟩
  rw [rho,ht.endpoint,c.univalent.leftInvOn_invFunOn hb,add_sub_cancel_right]

end LeanLibrary.ForwardReading
