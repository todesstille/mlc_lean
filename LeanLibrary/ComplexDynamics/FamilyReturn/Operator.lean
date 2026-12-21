module

public import LeanLibrary.ComplexDynamics.FamilyReturn.Selection

/-! A fixed choice of the operator prior to any parameter family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FamilyReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
open LeanLibrary.HolomorphicCollar
open LeanLibrary.MarkedAtlas LeanLibrary.MovingMark
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {F G h₀ : ℂ → ℂ → ℂ} {A y₀ : ℂ → ℂ} {p q : ℂ} {D₀ r₀ R₀ η : ℝ}
variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable {d : Profile} {δ μ : ℝ} {Ω : ℂ → Set ℂ} {φ ψ : ℂ → ℂ}

/-- The selected univalent coordinate agrees on the entire collar even
when the two constructions use different strip lengths and physical sources. -/
theorem unique_on_collar (bp : Program d l μ C δ) (hf : Based h S)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (hs : Sign s)
    (hN : Fits d.C a N) (hm : Fits d.C a m)
    (hφ : Produced d h S a s l (a⁻¹.re-C) N t φ)
    (hψ : Produced d h V a s l (a⁻¹.re-C) m v ψ) : EqOn φ ψ collar := by
  obtain ⟨ht,_,_,hp⟩ := bp.supply h S hf a ha hn hr
  have pq := bp.setup.start hf.base (ball_subset_ball bp.small ha)
    ⟨hn,hr.trans (le_abs_self _)⟩ ht
  have hh : ∃ᶠ z : ℂ in 𝓝[≠] 0, (φ ∘ L) z = (ψ ∘ L) z := by
    apply (HolomorphicCollar.high hs d.H).frequently.mono
    rintro z ⟨w,hw,hhi,hc,he⟩
    obtain ⟨u,hu,hu'⟩ := hψ.2.2 _ hw hhi hc
    have hu'' := sample_eq pq (hp _ hN).1 (hp _ hm).1 hφ.1 hψ.1 hφ.2.2 hw hhi hc hu
    rw [comp_apply,comp_apply,← he]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hu''.trans hu'.symm)
  have he (f) (hf' : ParabolicReturn.Normalized f) :
      AnalyticOnNhd ℂ (f ∘ L) (ball 0 0.999) :=
    hf'.analytic.comp (chart_analytic.mono (ball_subset_ball (by norm_num))) (mapsTo_image L _)
  have hc := (he _ hφ.2.1.normal).eqOn_of_preconnected_of_frequently_eq
    (he _ hψ.2.1.normal) (convex_ball (0:ℂ) 0.999).isPreconnected
    (mem_ball_self (by norm_num)) hh
  rintro _ ⟨z,hz,rfl⟩
  exact hc hz

abbrev Operator := (ℂ → ℂ) → Set ℂ → ℂ → ℂ → ℂ → ℂ

structure RightOperator (R : Operator) (l : ℕ) (μ C δ : ℝ) : Prop where
  active : ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
    ∀ s, Sign s → μ ≤ a⁻¹.re-C ∧ Active h S a s l (a⁻¹.re-C) (R h S a s)
  holomorphic : ∀ {F Ω A S}, Inputs F Ω A S δ → Right A S → ∀ s, Sign s →
    Normalizers (fun p => R (F p) (Ω p) (A p) s) S ∧
      AnalyticOnNhd ℂ (fun p => angle (F p) (A p) s) S
  independent : ∀ h S V, Based h S → Based h V → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 →
    |a.im| ≤ a.re → ∀ s, Sign s → EqOn (R h S a s) (R h V a s) collar

theorem operator_of_program (bp : Program d l μ C δ) :
    ∃ R, RightOperator R l μ C δ := by
  have avail (h S) (hf : Based h S) (a) (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0)
      (hr : |a.im| ≤ a.re) (s) (hs : Sign s) :
      ∃ φ i t, Fits d.C a i ∧ Produced d h S a s l (a⁻¹.re-C) i t φ := by
    obtain ⟨_,_,⟨i,hi⟩,hp⟩ := bp.supply h S hf a ha hn hr
    obtain ⟨t,φ,ha⟩ := (hp i hi).2 s hs
    exact ⟨φ,i,t,hi,ha⟩
  choose! R hR using avail
  refine ⟨R,?_,?_,?_⟩
  · intro h S hf a ha hn hr s hs
    obtain ⟨_,_,_,_,hφ,_⟩ := hR _ _ hf _ ha hn hr _ hs
    exact ⟨(bp.supply h S hf a ha hn hr).2.1,hφ⟩
  · intro F Ω A S fp rp s hs
    exact selection bp fp rp hs fun p hp =>
      hR _ _ (fp.based _ hp) _ (fp.small hp) (fp.sectorial _ hp).1 (rp _ hp) _ hs
  · intro h S V hf hv a ha hn hr s hs
    obtain ⟨_,_,hN,hφ⟩ := hR _ _ hf _ ha hn hr _ hs
    obtain ⟨_,_,hm,hψ⟩ := hR _ _ hv _ ha hn hr _ hs
    exact unique_on_collar bp hf ha hn hr hs hN hm hφ hψ

end LeanLibrary.FamilyReturn
