module

public import LeanLibrary.ComplexDynamics.HornAssembly.Compare

/-! HornAssembly — Outer. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAssembly
open LeanLibrary.HornExterior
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

variable {S₁ : ℕ → Set ℂ} {E₁ : ℕ → ℂ → ℂ} {A₀ : ℝ}

def sheetAt (F₀ : ℕ → ℂ → ℂ) (a₀ : ℕ → ℂ) (G₀ U₀ : ℕ → ℂ → ℂ)
    (H : ℝ) (i : ℕ) := CriticalUnion.joint (F₀ i) (a₀ i) (G₀ i) (U₀ i) H

def region (s : ℂ) (H A₀ : ℝ) (Z₁ : ℕ → ℂ → ℂ) (M₁ : ℕ → ℝ) (i : ℕ) :=
  ConicalTube.tube s H A₀ (Z₁ i '' band (M₁ i))

theorem outside (q : Series F₀ Ω a₀ s k₀ M M₁ R H G₀ U₀ U₁ Z₁ Y₀)
    (hs : Sign s) (ht : Tendsto M atTop atTop) (ha : Tendsto a₀ atTop (𝓝 0))
    (hJ : ∀ᶠ i in atTop, Rigid (F₀ i) (a₀ i) (U₀ i) (M i) H J)
    (hc : 0 ≤ A₀) (hn : ∀ᶠ i in atTop, Narrow (Z₁ i '' band (M₁ i)) A₀)
    (he : Joint E₁ 0 x) (hb : ∀ᶠ i in atTop,
      Starts s (twist (F₀ i) (turn (a₀ i))) (U₀ i) (S₁ i) n (M i) r K (E₁ i)) :
    let g := sheetAt F₀ a₀ G₀ U₀ H
    let A := region s H A₀ Z₁ M₁
    Outside F₀ a₀ s U₀ M (fun i => horn s (E₁ i) (g i) (A i) r) E₁
      (fun i => zone (E₁ i) (g i) (A i) r) x := by
  intro g A
  refine ⟨hs,q.mono (fun _ h => h.clear.toNormalized),he,?_⟩
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_ge (retreat H (A₀+3) ε)
  have he' : Tendsto (fun i => 120*‖a₀ i‖) atTop (𝓝 0) := by
    simpa using ha.norm.const_mul 120
  filter_upwards [q,hJ,hn,hb,he'.eventually (ge_mem_nhds hε),
    ht.eventually (eventually_ge_atTop (widthNeeded J (A₀+3))),
    ht.eventually (eventually_ge_atTop (3*K)),
    ht.eventually (eventually_ge_atTop (3*((n:ℝ)+m))),
    ht.eventually (eventually_ge_atTop (3*(m+retreat H (A₀+3) ε)))]
      with i hi hJ' hn' hb' hv hw hk hm' hm''
  rintro _ ⟨z,hz,rfl⟩
  by_cases hh : ‖z‖ < ε
  · exact Or.inl ⟨z,by simpa using hh,rfl⟩
  have ht' : (1:ℂ) ∈ band (M₁ i) :=
    ⟨AttractingSector.one_mem,by rw [one_re];linarith [hi.located.width,hi.located.large]⟩
  exact Or.inr (HornExterior.witness hJ' hi.clear hi.principal hs hn'
    ⟨1,ht',hi.lift.mark⟩ hc hw hε hv hm (by linarith) hb' (by linarith) (by linarith)
    (by linarith) _ hz (le_of_not_gt hh))

end LeanLibrary.HornAssembly
