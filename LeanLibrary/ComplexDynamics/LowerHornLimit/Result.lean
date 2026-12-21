module

public import LeanLibrary.ComplexDynamics.LowerHornLimit.Anchor

/-! LowerHornLimit — Result. -/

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

/-- Both genuine logarithms, with the same mark and no choice of an integer
at the outgoing end. The lower anchor is available at every large fixed depth. -/
theorem both {N₀ : ℕ → ℂ → ℂ} (hf : CriticalInverse.Based h V) (hu : Reference h U)
    (b : BranchTransport.Family h V criticalValue (OutgoingPassage.changes F a₀) N₀ Ω)
    (hr : Range a₀ M C)
    (he : ∀ᶠ i in atTop, Framed (F i) (a₀ i) (G₀ i) (M i) H n)
    (hs : Sign s) (hL : ∀ᶠ i in atTop, Lift s (band (M i)) (G₀ i) (X i)) :
    ∃ (g Z₁ Z₂ : ℂ → ℂ), Repeller h g C ∧
      (∀ w ∈ outlet C, Moves (OutletSelectionLimit.shifted a₀ G₀) g w) ∧
      Reading X U Z₁ s target ∧ Lift s target U Z₁ ∧
      Reading (OutletSelectionLimit.shifted a₀ X) g Z₂ s (outlet C) ∧
      ∀ l : ℕ, n ≤ l → 2+231*(n:ℝ)-l < C →
      ∃ x ∈ outlet C, x ∈ tube n l (lowerPoint H) ∧
        OutgoingRigidity.follows h OutgoingPassage.core l (g x) (U (lowerPoint H)) ∧
        Z₂ x = Z₁ (lowerPoint H) - cost h l (g x) / ChildLift.factor s := by
  have d := moving_of_family hf hu b hr he
  obtain ⟨g,S,m,_,hg,hm,_⟩ := d.repeller
    (fun _ hz => SourceMotion.family_limit b (hf.contains hz))
  have hlim : Limit (OutletSelectionLimit.shifted a₀ G₀) g C :=
    ⟨hg.regular,fun _ hz => (hm _ hz).limit⟩
  have ht : Tendsto M atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun r => ?_
    filter_upwards [hr.room,hr.grows.eventually (eventually_ge_atTop (r-C))] with i hi h
    linarith
  have seed := PetalLimit.from_normalized hf hu ht b (he.mono fun _ h => h.data.1)
    (he.mono fun _ h => h.data.2)
  obtain ⟨Z₁,h₁,h₁'⟩ := MovingHornLog.incoming seed b hs hL
  obtain ⟨hw,hw'⟩ := lower_mem H
  have hz := (h₁.moves _ hw').limit.eval (u := id) tendsto_id tendsto_const_nhds
  have hx := (seed.changes (lowerPoint H) (by norm_num [lowerPoint])).limit.eval
    (u := id) tendsto_id tendsto_const_nhds
  have avail {l : ℕ} (hl : n ≤ l) (hc : 2+231*(n:ℝ)-l < C) :=
    outgoing_log d hlim hg.toChart hs hL hw hx hz hl hc
  obtain ⟨l,hl⟩ := exists_nat_gt (max (n:ℝ) (2+231*(n:ℝ)-C))
  obtain ⟨hh,ht'⟩ := max_lt_iff.mp hl
  obtain ⟨Z₂,x,h₂,_⟩ := avail (l := l) (by exact_mod_cast hh.le) (by linarith)
  refine ⟨g,Z₁,Z₂,hg,hm,h₁,h₁',h₂,?_⟩
  intro j hj hc
  obtain ⟨Z,x,hZ,hx,ht,hf,he⟩ := avail hj hc
  have hx' := mem_interior_iff_mem_nhds.mpr ((outlet_open C).mem_nhds hx)
  exact ⟨x,hx,ht,hf,(tendsto_nhds_unique ((h₂.moves _ hx').limit.eval (u := id) tendsto_id tendsto_const_nhds)
    ((hZ.moves _ hx').limit.eval (u := id) tendsto_id tendsto_const_nhds)).trans he⟩

end LeanLibrary.LowerHornLimit
