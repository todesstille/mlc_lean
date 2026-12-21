module

public import LeanLibrary.ComplexDynamics.ParentContinuation.Bound
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! ParentContinuation — Vitali. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParentContinuation
open LeanLibrary.CriticalUnion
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
variable {Y₀ : ℕ → ℂ → ℂ}

theorem major_cont : ContinuousOn major CriticalUnion.middle := by
  intro z hz
  have he : |z.re| < 1 := hz
  have hu : ContinuousAt (fun z : ℂ => 1-|z.re|) z := by fun_prop
  exact (continuousAt_const.add (continuousAt_const.div (hu.pow 2)
    (pow_ne_zero _ (sub_pos.mpr he).ne'))).continuousWithinAt

theorem bounded (d : ∀ i, Patch (F i) (X i) H ∨ F i = 0) :
    TauCeti.IsLocallyBoundedOn F (CriticalUnion.cover H) := by
  apply TauCeti.isLocallyBoundedOn_def.mpr
  intro K hk hK
  have hm : K ∩ (CriticalUnion.high H)ᶜ ⊆ CriticalUnion.middle :=
    fun _ hz => (hk hz.1).resolve_right hz.2
  obtain ⟨r,hr⟩ := (hK.inter_right (high_open H).isClosed_compl).exists_bound_of_continuousOn
    (major_cont.mono hm)
  refine ⟨max 1 r,?_⟩
  intro i z hz
  rcases d i with hd|hd
  · by_cases hh : z ∈ CriticalUnion.high H
    · exact (hd.small _ hh).trans (le_max_left ..)
    have ht : z ∈ K ∩ (CriticalUnion.high H)ᶜ := ⟨hz,hh⟩
    exact (hd.bound (hm ht)).trans ((le_abs_self _).trans ((hr z ht).trans (le_max_right ..)))
  rw [hd,Pi.zero_apply,norm_zero]
  exact zero_le_one.trans (le_max_left ..)

def overlap := {z : ℂ | 0 < z.re ∧ z.re < 1}

theorem overlap_in (H : ℝ) : overlap ⊆ CriticalUnion.cover H :=
  fun _ hz => Or.inl (source_mid ⟨hz.1.le,hz.2⟩)

theorem overlap_acc : AccPt (1/2:ℂ) (𝓟 overlap) := by
  have ho : IsOpen overlap :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have he : (1/2:ℂ) ∈ overlap := by norm_num [overlap]
  have ht := eventually_nhdsWithin_of_eventually_nhds (s := ({(1/2:ℂ)}ᶜ)) (ho.eventually_mem he)
  exact frequently_mem_iff_neBot.mp ht.frequently

theorem propagate (d : ∀ᶠ i in atTop, Patch (F i) (X i) H)
    (hu : ∀ w : ℂ, 1 < w.re → Moves X U w) :
    ∃ f, (∀ z ∈ CriticalUnion.cover H, Moves F f z) ∧
      ∀ z ∈ overlap, f z = U (z+1) := by
  classical
  let G (i : ℕ) := if Patch (F i) (X i) H then F i else 0
  have he : ∀ᶠ i in atTop, G i = F i := d.mono fun _ hi => ite_eq_left hi
  have hg (i : ℕ) : Patch (G i) (X i) H ∨ G i = 0 := by
    unfold G
    split_ifs with hh
    · exact Or.inl hh
    · exact Or.inr rfl
  have ha (i : ℕ) : AnalyticOnNhd ℂ (G i) (CriticalUnion.cover H) := by
    rcases hg i with hi|hi
    · exact hi.analytic
    rw [hi]
    exact fun _ _ => analyticAt_const
  have hh (z : ℂ) (hz : z ∈ overlap) : Tendsto (fun i => G i z) atTop (𝓝 (U (z+1))) := by
    have hc := (hu (z+1) (by rw [add_re,one_re];linarith [hz.1])).limit.eval
      (u := id) tendsto_id tendsto_const_nhds
    apply hc.congr'
    filter_upwards [d,he] with i hi hi'
    rw [hi',hi.agrees _ ⟨hz.1.le,hz.2⟩]
    rfl
  obtain ⟨f,hf,hq,hl⟩ := TauCeti.vitali_of_tendsto (g := fun z => U (z+1))
    (cover_open H) (connected H) (fun i => (ha i).differentiableOn) (bounded hg)
    (overlap_in H) (overlap_in H (by norm_num [overlap] : (1/2:ℂ) ∈ overlap)) overlap_acc hh
  refine ⟨f,?_,fun _ hz => hq hz⟩
  intro z hz
  have h₀ := of_domain (cover_open H) hz (hf.analyticOnNhd (cover_open H)) (Eventually.of_forall ha) hl
  exact h₀.replace ((index_limit.eventually he).mono fun _ hi => congrFun hi.symm _)

end LeanLibrary.ParentContinuation
