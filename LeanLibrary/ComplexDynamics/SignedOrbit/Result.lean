module

public import LeanLibrary.ComplexDynamics.SignedOrbit.Collar

/-! Analytic closure and full marked lifts on both input sectors. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedOrbit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.CylinderOrbit LeanLibrary.ReflectedLift LeanLibrary.SectorReflection
open scoped ComplexConjugate
open LeanLibrary.CylinderGerm
open LeanLibrary.SectorAtlas LeanLibrary.FatouStrip LeanLibrary.PetalProjection
open LeanLibrary.TransitionGerm LeanLibrary.PeriodicLift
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

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

variable {F π₀ : ℂ → ℂ} {τ : ℕ → ℕ} {i : ℕ} {A : ℝ} {φ : ℂ → ℂ}

def Realization (h : ℂ → ℂ) (S : Set ℂ) (a b : ℂ) (A : ℝ) (l : ℕ) :=
  ∃ g φ π₀, Extended g φ ∧ Lifts (twist h (turn a)) (source S a)
    (twist g (turn b)) (source (φ '' domainV) b) π₀ A l

theorem twist_analytic (dh : Based h S) (a : ℂ) :
    AnalyticOnNhd ℂ (twist h (turn a)) (source S a) := by
  intro z hz
  exact (dh.analytic _ hz).comp (f := fun z => turn a * z)
    (analyticAt_const.fun_mul analyticAt_id)

theorem Realization.reflect (d : Realization h S a b A l) (dh : Based h S) :
    Realization (mirror h) (reflectSet S) (angleMirror a) (angleMirror b) A l := by
  obtain ⟨g,φ,Z,hg,hz⟩ := d
  have db : Based g (φ '' domainV) := Or.inr ⟨φ,hg.represents,rfl⟩
  have hr := hz.reflect (twist_analytic dh a) (twist_analytic db b)
  rw [reflected_map,reflected_map,mirror_source,mirror_source,mirror_image] at hr
  exact ⟨_,_,_,hg.reflected,hr⟩

theorem positive :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∀ h S, Based h S →
      ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re → M ≤ a⁻¹.re-C ∧
        ∀ s, Sign s → Realization h S a (-(angle h a s)) (a⁻¹.re-C) l := by
  obtain ⟨C,hC,h⟩ := analytic_returns
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro M
  obtain ⟨δ,hδ,hd⟩ := hl M
  refine ⟨δ,hδ,?_⟩
  intro f S hf a ha hn hs
  obtain ⟨p,hp,hm,_,ho⟩ := hd f S hf a ha hn hs
  refine ⟨hm.trans hp.le,?_⟩
  intro s hsign
  obtain ⟨φ,d⟩ := ho s hsign
  rw [← hp]
  exact ⟨restriction φ,φ,read p s,⟨d.normal,fun _ hz => d.normal.equation hz⟩,of_output d⟩

theorem mirror_twice_angle (a : ℂ) : angleMirror (angleMirror a) = a := by
  simp [angleMirror]

theorem mirror_reciprocal (a : ℂ) : (angleMirror a)⁻¹.re = -a⁻¹.re := by
  simp [angleMirror,← map_inv₀]

theorem mirror_set_twice (S : Set ℂ) : reflectSet (reflectSet S) = S := by
  ext z
  simp [reflectSet]

theorem window_radius : ∃ δ > 0, ball (0:ℂ) δ ⊆ turn ⁻¹' FixedPointSplitting.window := by
  apply Metric.mem_nhds_iff.mp
  apply turn_jet.2.2.continuousAt.preimage_mem_nhds
  rw [turn_jet.2.1]
  exact isOpen_ball.mem_nhds (mem_ball_self (by norm_num [QuantitativeInverse.radius]))

/-- Both signs of the input sector, both cylinder ends, any sufficiently
large fixed return depth. Width loss is independent of all four choices. -/
theorem signed_returns :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∀ h S, Based h S →
      ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ |a.re| → M ≤ |a⁻¹.re|-C ∧
        ∀ s, Sign s → Realization h S a (-(angle h a s)) (|a⁻¹.re|-C) l := by
  obtain ⟨C,hC,h⟩ := positive
  obtain ⟨e,he,hwin⟩ := window_radius
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro M
  obtain ⟨δ,hδ,hd⟩ := hl M
  refine ⟨min δ e,by positivity,?_⟩
  intro f S hf a ha hn hs
  have ha' := ball_subset_ball (min_le_left δ e) ha
  have hw : turn a ∈ FixedPointSplitting.window := hwin (ball_subset_ball (min_le_right δ e) ha)
  rcases le_total 0 a.re with hr|hr
  · rw [abs_of_nonneg hr] at hs
    rw [abs_of_nonneg (show 0 ≤ a⁻¹.re by rw [inv_re];exact div_nonneg hr (normSq_nonneg a))]
    exact hd f S hf a ha' hn hs
  rw [abs_of_nonpos hr] at hs
  have hm := mirror_based hf
  obtain ⟨h₁,h₂⟩ := hd _ _ hm (angleMirror a)
    (by simpa [angleMirror,mem_ball_zero_iff] using ha')
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hs)
  rw [abs_of_nonpos (show a⁻¹.re ≤ 0 by
    rw [inv_re]
    exact div_nonpos_of_nonpos_of_nonneg hr (normSq_nonneg a)),← mirror_reciprocal]
  refine ⟨h₁,?_⟩
  intro s hsign
  have h₃ := (h₂ s hsign).reflect hm
  rw [mirror_twice,mirror_set_twice,mirror_twice_angle,mirror_angle hf.base hw] at h₃
  have heq (b : ℂ) : angleMirror (-angleMirror b) = -b := by simp [angleMirror]
  rwa [heq] at h₃

end LeanLibrary.SignedOrbit
