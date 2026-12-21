module

public import LeanLibrary.ComplexDynamics.MovingHornLog.Reading

/-! MovingHornLog — Incoming. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingHornLog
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

theorem compact_lift (h : ∀ᶠ n in atTop, Lift s (A₀ n) (G₀ n) (X n) ∧ AnalyticOnNhd ℂ (G₀ n) (A₀ n))
    {K : Set ℂ} (hi : ∀ᶠ n in atTop, K ⊆ A₀ n)
    (he : ∀ᶠ n in atTop, ∀ z ∈ K, F n z = G₀ n z) :
    ∀ᶠ n in atTop, ContinuousOn (X n) K ∧ AnalyticOnNhd ℂ (X n) (interior K) ∧
    ∀ z ∈ K, Complex.exp (ChildLift.factor s * X n z) = F n z / criticalValue := by
  filter_upwards [h,hi,he] with n hn hm ht
  exact ⟨hn.1.cont.mono hm,fun _ hz => (lift_analytic hn.1 hn.2).analyticAt
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hz) hm),
    fun _ hz => by rw [ht _ hz];exact ChildLift.scale hn.1 (hm hz)⟩

theorem incoming (d : StripSeed.Incoming h V U G₀ F M)
    {N₀ : ℕ → ℂ → ℂ} (b : BranchTransport.Family h V criticalValue G₀ N₀ Ω)
    (hs : Sign s) (hL : ∀ᶠ n in atTop, Lift s (band (M n)) (F n) (X n)) :
    ∃ Z, Reading X U Z s target ∧ Lift s target U Z := by
  let G := fun n => StripSeed.seed h U N₀ F n ∘ U
  have hd : Data G X U s target := by
    refine ⟨hs,convex_halfSpace_re_ge 1,d.model.analytic,fun _ hz => (d.model.small _ hz).1,?_,?_⟩
    · intro z hz
      exact (StripSeed.seed_lift d b hz).1.comp (AnalyticMotion.stationary (d.model.analytic _ hz))
    intro K hk hi
    obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
    refine compact_lift (hL.and d.analytic) ?_ (StripSeed.agrees d b hk hi)
    filter_upwards [d.grows.eventually (eventually_ge_atTop r)] with n hn z hz
    exact ⟨hi hz,(Complex.re_le_norm _).trans ((hr z hz).trans hn)⟩
  have hb : Anchor X target (fun _ => 1) 1 0 :=
    ⟨AttractingSector.one_mem,Eventually.of_forall fun _ => AttractingSector.one_mem,
      tendsto_const_nhds,tendsto_const_nhds.congr' (hL.mono fun _ hn => hn.mark.symm)⟩
  obtain ⟨Z,hZ,hz⟩ := hd.reading hb (isCompact_singleton (x := 1)) (singleton_subset_iff.mpr
    AttractingSector.one_mem) isPreconnected_singleton rfl (Eventually.of_forall fun _ => rfl)
  refine ⟨Z,hZ,hs,hZ.continuous,?_,hz⟩
  intro z hu
  change criticalValue * Complex.exp (ChildLift.factor s * Z z) = _
  rw [hZ.projects _ hu,mul_div_cancel₀ _ (by norm_num [criticalValue] : criticalValue ≠ 0)]

end LeanLibrary.MovingHornLog
