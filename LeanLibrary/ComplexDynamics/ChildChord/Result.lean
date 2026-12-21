module

public import LeanLibrary.ComplexDynamics.ChildChord.Bound

/-! ChildChord — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildChord
open LeanLibrary.PassageChord LeanLibrary.ChildSlope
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

theorem tilt (p : Passage h a D R ρ W) (hp : 0 ≤ ρ)
    (ht : |a⁻¹.im| ≤ ρ*a⁻¹.re) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (d : Transport h Z a t (LiftPassage.projected h a W N) U N n B ε)
    (hl : PetalMotion.Label h Z) (q : Lift s (band B) U Y)
    (h1 : (1:ℂ) ∈ band B) (hz : z ∈ band B) (hwz : w ∈ band B) :
    |(Y z-Y w).re| ≤ loss n ρ + 4*ρ*|(Y z-Y w).im| := by
  have ha := p.control.input
  have hc : ‖fixedPt h a‖ ≤ 1 := by linarith [ha.upper,ha.small]
  have hs : fixedPt h a ≠ 0 := norm_pos_iff.mp
    (by linarith [ha.lower,norm_pos_iff.mpr ha.nonzero])
  obtain ⟨hw,hb⟩ := cylinder_log p hp ht hn hc hs
  obtain ⟨G,hg,he⟩ := TransportWinding.compare d hl
  have hw' : ContinuousOn (fun z => PassageLog.coord h a W N (t+z)) (band B) :=
    hw.comp (continuous_const.add continuous_id).continuousOn d.inside
  refine bound (x := fixedPt h a) q h1 hp hg.continuousOn hw' ?_
    (fun z hz => (he z hz).2) hz hwz ?_
  · intro v h
    rw [(he v h).1]
    exact (hb _ (d.inside v h)).1
  exact PassageChord.chord p hp ht hn (d.inside z hz) (d.inside w hwz)

theorem precise_tilt (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hi : Sign i)
    (ht : |a⁻¹.im| ≤ d.ρ*a⁻¹.re)
    (q : Lift s (band (a⁻¹.re-C+1)) (T h V a i) Y) (hz : z ∈ band (a⁻¹.re-C+1)) (hwz : w ∈ band (a⁻¹.re-C+1)) :
    |(Y z-Y w).re| ≤ loss (d.J+1) d.ρ + 4*d.ρ*|(Y z-Y w).im| := by
  obtain ⟨N,t,hN,b⟩ := e.data _ _ hb _ ha hn hr _ hi
  obtain ⟨h₁,_,_,h₂⟩ := e.setup.supply h V hb a ha hn hr
  have hp := e.setup.setup.start hb.base (ball_subset_ball e.setup.small ha)
    ⟨hn,hr.trans (le_abs_self _)⟩ h₁
  have hd := e.setup.setup.setup
  exact tilt hp ((mul_pos AbelSeam.cost_pos hd.step).le.trans hd.budget)
    ht (h₂ N hN).1 b.setup.transport (e.label _ hb.base) q
    ⟨show 1 ≤ (1:ℂ).re by simp,by rw [one_re]; exact b.setup.panel.clear.width⟩ hz hwz

theorem signed_tilt (e : Precise ε d l μ C δ L O T) (hb : CriticalInverse.Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hf : LiftSeam.sector a) (hi : Sign i)
    (ht : |a⁻¹.im| ≤ d.ρ*|a⁻¹.re|)
    (q : Lift s (band (|a⁻¹.re|-C+1)) (surface T h V a i) Y) (hz : z ∈ band (|a⁻¹.re|-C+1)) (hwz : w ∈ band (|a⁻¹.re|-C+1)) :
    |(Y z-Y w).re| ≤ loss (d.J+1) d.ρ + 4*d.ρ*|(Y z-Y w).im| := by
  by_cases hp : 0 < a.re
  · have hh : 0 ≤ a⁻¹.re := by rw [inv_re];exact div_nonneg hp.le (normSq_nonneg _)
    rw [abs_of_nonneg hh] at ht q hz hwz
    rw [surface,ite_eq_left hp] at q
    exact precise_tilt e hb ha hf.1 (by simpa [abs_of_pos hp] using hf.2) hi ht q hz hwz
  have ha' : angleMirror a ∈ ball (0:ℂ) δ := by simpa [angleMirror] using ha
  have hn : angleMirror a ≠ 0 := by simp [angleMirror,hf.1]
  have hr : |(angleMirror a).im| ≤ (angleMirror a).re := by
    simpa [angleMirror,abs_of_nonpos (not_lt.mp hp)] using hf.2
  have hh : a⁻¹.re ≤ 0 := by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (normSq_nonneg _)
  rw [abs_of_nonpos hh,← mirror_reciprocal] at ht q hz hwz
  rw [surface,ite_eq_right hp] at q
  have hq := q
  have hs := flip_sign q.sign
  rw [← neg_neg s] at hq
  have hv := reflected_lift hq hs
  rw [mirror_twice] at hv
  have he : (angleMirror a)⁻¹.im = a⁻¹.im := by simp [angleMirror,neg_div]
  have ht' := precise_tilt e (mirror_based hb) ha' hn hr hi (by rw [he];exact ht)
    hv (conj_band hz) (conj_band hwz)
  rw [sub_im,abs_sub_comm (Y z).im]
  simpa [mirror,← map_sub] using ht'

end LeanLibrary.ChildChord
