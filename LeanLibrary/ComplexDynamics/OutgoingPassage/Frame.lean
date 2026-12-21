module

public import LeanLibrary.ComplexDynamics.OutgoingTrace.Result

/-! The actual outgoing chart for uniformly framed vertical strips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingPassage
open LeanLibrary.OutgoingRigidity LeanLibrary.OutletSelectionLimit LeanLibrary.AnalyticMotion
open LeanLibrary.OutgoingTrace LeanLibrary.UpperHornAnchor
open LeanLibrary.TransportWinding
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

variable {E₀ : ℂ → ℂ}

variable {C δ μ : ℝ} {a₀ : ℕ → ℂ} {M : ℕ → ℝ} {F X G₀ : ℕ → ℂ → ℂ} {Ω : ℕ → Set ℂ}

def core := closedBall (0:ℂ) (QuantitativeInverse.radius/4)

theorem local_core : localDisk ⊆ core := ball_subset_closedBall

theorem core_small : core ⊆ ball (0:ℂ) (4/27) :=
  closedBall_subset_ball (by norm_num [QuantitativeInverse.radius])

theorem core_unit : core ⊆ ball (0:ℂ) (1/2) :=
  core_small.trans (ball_subset_ball (by norm_num))

def Framed (h : ℂ → ℂ) (a : ℂ) (U : ℂ → ℂ) (B H : ℝ) (n : ℕ) :=
  ∃ V r D W N t, Frame h V a U B r n H D W N t

theorem Framed.data (d : Framed h a U B H n) :
    Input h a ∧ NormalizedTransit.Normalized h a B U := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,_,_,_,_,_,_,_,_,_,_,_,hu,_⟩ := d
  exact ⟨p.control.input,hu⟩

theorem Framed.upper (d : Framed h a U B H n) (hw : w ∈ sectionAt H)
    (hr₀ : 20000*(n:ℝ) ≤ a⁻¹.re) :
    ∃ z, ‖z-w‖ ≤ limitError (330*n) H w ∧
      ∀ l : ℕ, n ≤ l → 10000*((n:ℝ)+l) ≤ a⁻¹.re →
        follows (twist h (turn a)) core l (U (z-l+a⁻¹)) (U w) := by
  obtain ⟨V,r,D,W,N,t,R,ρ,ε,K,Z,m,p,hn,hv,d,u,win,b,hD,hk,hB,_,ha,_,rfl⟩ := d
  have e : Room a t B r := ⟨u.large,by linarith [u.interior,Nat.cast_nonneg (α := ℝ) m]⟩
  have hr : r ≤ n := by linarith [b.left,b.depth,win.budget,tolerance_pos]
  have hw' : w ∈ CubicLog.strip := ⟨hw.1.le,hw.2.1.le⟩
  have ht := UpperHornAnchor.estimate p hn win b hD hk ha le_rfl
    (by linarith :
      10000*(r+(n:ℝ)) ≤ a⁻¹.re) hw' hw.2.2
  refine ⟨PhysicalFlight.entry h a D W N n t w+n-a⁻¹,?_,?_⟩
  · rw [show PhysicalFlight.entry h a D W N n t w+n-a⁻¹-w =
      PhysicalFlight.entry h a D W N n t w-w+n-a⁻¹ by ring]
    exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  intro l hl hh
  have hb : 10000*(r+l) ≤ a⁻¹.re := by linarith
  have hc := both_ends p hn hv win d e b hD hk hB hl hb
  have high := hw.2.2.le.trans (le_abs_self _)
  have he := (entry_pad p hn win (PhysicalFlight.sufficient b hw' hD hk high).2 hl hb).1
  have hy : PhysicalFlight.entry h a D W N n t w + n - a⁻¹ - l + a⁻¹ =
      PhysicalFlight.entry h a D W N l t w := by rw [he,Nat.cast_sub hl];ring
  rw [hy]
  have hh' := hc.orbit w hw' high
  exact ⟨hh'.last,fun _ hi => local_core (hh'.stays _ hi)⟩

end LeanLibrary.OutgoingPassage
