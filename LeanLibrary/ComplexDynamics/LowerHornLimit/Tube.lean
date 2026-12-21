module

public import LeanLibrary.ComplexDynamics.LowerHornLimit.Cost

/-! LowerHornLimit — Tube. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LowerHornLimit
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornClock LeanLibrary.TransportWinding
open LeanLibrary.OutgoingPassage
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
variable {A₀ : ℕ → Set ℂ} {c : ℂ}
variable {p q : ℕ → ℂ}

def tube (n l : ℕ) (w : ℂ) := closedBall (w - (↑(l-n) : ℂ)) (230*(n:ℝ))

theorem tube_small (hw : w ∈ CubicLog.strip) (hl : n ≤ l) (hc : 2+231*(n:ℝ)-l < C) :
    tube n l w ⊆ outlet C := by
  intro z hz
  have ht := (abs_re_le_norm _).trans (mem_closedBall_iff_norm.mp hz)
  rw [sub_re,sub_re,natCast_re,Nat.cast_sub hl] at ht
  exact show z.re < C by linarith [(abs_le.mp ht).2,hw.2]

structure Visit (h : ℂ → ℂ) (a s : ℂ) (Y Z : ℂ → ℂ) (w : ℂ) (n l : ℕ) (z : ℂ) : Prop where
  inside : z ∈ tube n l w
  orbit : OutgoingRigidity.follows (twist h (turn a)) OutgoingPassage.core l
    (Y (z+a⁻¹)) (Y w)
  reading : ChildLift.factor s * (Z w - Z (z+a⁻¹)) = travelLog h a l (Y (z+a⁻¹))

theorem visit (f₀ : Framed h a Y B H n) (hL : Lift s (band B) Y Z)
    (hw : w ∈ LowerHornClock.lower H) (hl : n ≤ l) (ht : 10000*((n:ℝ)+l) ≤ a⁻¹.re) :
    ∃ z, Visit h a s Y Z w n l z := by
  obtain ⟨V,r,D,W,N,t,R,ρ,ε,K,U,m,p,hn,hv,d,u,win,b,hD,hk,hB,_,_,hy,rfl⟩ := f₀
  have e : Room a t B r := ⟨u.large,by linarith [u.interior,Nat.cast_nonneg (α := ℝ) m]⟩
  have hr : r ≤ n := by linarith [b.left,b.depth,win.budget,tolerance_pos]
  have hc := LowerHornClock.from_passage p hn hv win d e b hD hk hB hl
    (by linarith) hy hL
  refine ⟨PhysicalFlight.entry h a D W N l t w - a⁻¹,
    mem_closedBall_iff_norm.mpr ((hc.center_bound _ hw).trans (by linarith)),?_,?_⟩
  · rw [sub_add_cancel]
    exact ⟨(hc.trip _ hw).last,fun _ hi => local_core ((hc.trip _ hw).stays _ hi)⟩
  rw [sub_add_cancel]
  exact hc.reading _ hw

theorem visits (d : Moving F G₀ a₀ M h U C H n)
    (hL : ∀ᶠ i in atTop, Lift s (band (M i)) (G₀ i) (X i))
    (hw : w ∈ LowerHornClock.lower H) (hl : n ≤ l) :
    ∃ p : ℕ → ℂ, ∀ᶠ i in atTop, Visit (F i) (a₀ i) s (G₀ i) (X i) w n l (p i) := by
  have he := ((d.frames.and hL).and (d.range.grows.eventually
    (eventually_ge_atTop (10000*((n:ℝ)+l))))).mono
    fun _ hi => visit hi.1.1 hi.1.2 hw hl hi.2
  obtain ⟨i₀,he'⟩ := eventually_atTop.mp he
  choose! z hz using he'
  exact ⟨z,(eventually_ge_atTop i₀).mono hz⟩

end LeanLibrary.LowerHornLimit
