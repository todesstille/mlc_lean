module

public import LeanLibrary.ComplexDynamics.PanelDisplacement.Delay

/-! PanelDisplacement — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelDisplacement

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

def liftPoint (s z : ℂ) := criticalValue * cylinder s z

def transition (s b : ℂ) (φ : ℂ → ℂ) (z v : ℂ) : Prop :=
  liftPoint s z ∈ active b φ ∧
  twist (restriction φ) (turn (-b)) (liftPoint s z) = liftPoint s v

def elapsed (s b : ℂ) (l : ℕ) (E : Label → ℂ → ℂ) (φ : ℂ → ℂ) (z v : ℂ) :=
  delay s b l E φ (liftPoint s z) + v - z

theorem resolve_lift (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (ht : transition s b φ z v) :
    ∃ i : Label, ∃ w ∈ cell s i, cylinder s z = cylinder s (E i w) ∧
      cylinder s w = cylinder s v ∧ elapsed s b l E φ z v = E i w - w + l + v - z := by
  obtain ⟨i,w,hw,hc,he,hf⟩ := d.lift_all ht.1.1 ht.1.2
  have hn : criticalValue ≠ 0 := by norm_num [criticalValue]
  refine ⟨i,w,hw,mul_left_cancel₀ hn he.symm,mul_left_cancel₀ hn (hf.symm.trans ht.2),?_⟩
  rw [elapsed,← he,delay_eq p d hw hc]

theorem whole (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (ht : transition s b φ z v) :
    ∃ k : ℤ, elapsed s b l E φ z v = k := by
  obtain ⟨i,w,_,hz,hv,he⟩ := resolve_lift p d ht
  rw [he]
  rcases (AlignedReturn.cylinder_eq p.sign).mp hz with ⟨u,hu⟩|⟨u,hu⟩ <;>
    rcases (AlignedReturn.cylinder_eq p.sign).mp hv with ⟨m,hm⟩|⟨m,hm⟩
  · exact ⟨l+(u:ℤ)+m,by push_cast;rw [hu,hm];ring⟩
  · exact ⟨l+(u:ℤ)-m,by push_cast;rw [hu,hm];ring⟩
  · exact ⟨l-(u:ℤ)+m,by push_cast;rw [hu,hm];ring⟩
  · exact ⟨l-(u:ℤ)-m,by push_cast;rw [hu,hm];ring⟩

theorem discrete_constant {X : Type*} [TopologicalSpace X] {D : Set X} {f : X → ℂ}
    (hc : IsPreconnected D) (hf : ContinuousOn f D)
    (hi : ∀ x ∈ D, ∃ k : ℤ, f x = k) {x y : X} (hx : x ∈ D) (hy : y ∈ D) : f x = f y := by
  have he (z : X) (hz : z ∈ D) : Complex.exp (f z * kappa) = 1 := by
    obtain ⟨k,hk⟩ := hi _ hz
    rw [hk,kappa,Complex.exp_int_mul_two_pi_mul_I]
  have ht := Complex.isCoveringMap_exp.constOn_of_comp hc
    (hf.mul (continuousOn_const (c := kappa)))
    (fun z hz w hw => Subtype.ext ((he z hz).trans (he w hw).symm)) hx hy
  exact mul_right_cancel₀ (by simp [kappa,Real.pi_ne_zero] : kappa ≠ 0) ht

theorem lift_cont (s : ℂ) : Continuous (liftPoint s) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr fun _ => analytic_cylinder.continuousAt)

theorem coherent {X : Type*} [TopologicalSpace X] {D : Set X} {Z T : X → ℂ}
    (p : Full h V a s U B l E) (d : Rotated s b (projection s E) φ)
    (hc : IsPreconnected D) (hz : ContinuousOn Z D) (ht : ContinuousOn T D)
    (hr : ∀ x ∈ D, transition s b φ (Z x) (T x)) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    elapsed s b l E φ (Z x) (T x) = elapsed s b l E φ (Z y) (T y) := by
  apply discrete_constant (f := fun u => elapsed s b l E φ (Z u) (T u)) hc _
    (fun u hu => whole p d (hr u hu)) hx hy
  intro u hu
  have hp : ContinuousWithinAt (liftPoint s ∘ Z) D u := ((lift_cont s).comp_continuousOn hz) _ hu
  exact (((delay_cont p d (hr u hu).1).comp_continuousWithinAt
    (f := liftPoint s ∘ Z) hp).add (ht _ hu)).sub (hz _ hu)

end LeanLibrary.PanelDisplacement
