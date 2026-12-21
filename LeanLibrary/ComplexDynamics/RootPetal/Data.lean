module

public import LeanLibrary.ComplexDynamics.RootPetal.Parameters

/-! RootPetal — Data. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RootPetal

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

def width (n : ℕ) (C : ℝ) (u : ℂ) := (angle n u)⁻¹.re - C

structure Data (n l : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ) : Prop where
  size : δ ≤ 1/4
  small : ∀ u ∈ ball (-1:ℂ) δ, ‖turn u‖ ≤ 2
  angle : AnalyticOnNhd ℂ (LeanLibrary.CriticalShot.angle n) (ball (-1:ℂ) δ)
  motion : Motion (fun _ => Qzero) (fun _ => univ) (LeanLibrary.CriticalShot.angle n)
    (ball (-1:ℂ) δ) 1 l C (n-C) Y G

theorem data :
    ∃ δ > 0, ∃ C > 0, ∀ᶠ l in atTop, ∀ᶠ n in atTop, ∃ Y G, Data n l C δ Y G := by
  obtain ⟨δ,hd,hδ,hb⟩ := radius
  obtain ⟨C,hC,h⟩ := common_motion
  refine ⟨δ,hd,C,hC,?_⟩
  filter_upwards [h] with l hl
  obtain ⟨r,hr,L,hs⟩ := hl 3
  filter_upwards [inputs hδ hr,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop L)] with n hn hm
  obtain ⟨Y,G,_,hg⟩ := hs (B := n-C) hn (fun _ hu => (input_angle hu hδ n).2.2.1)
    (show LeanLibrary.SheetVertex.Sign 1 from Or.inl rfl) (T := (n:ℝ)+1) (by linarith)
    (fun _ hu => (input_angle hu hδ n).2.2.2) (by linarith)
  exact ⟨Y,G,hδ,hb,hn.angle,hg⟩

def row (n : ℕ) (Y : ℂ → ℂ → ℂ) (u : ℂ) := physicalPoint (angle n u) (Y u)
def horn (G : ℂ → ℂ → ℂ) (u : ℂ) := project (G u) (turn u)

variable (d : Data n l C δ Y G) (hu : u ∈ ball (-1:ℂ) δ)
include d hu

theorem Data.width_bound : (n:ℝ)-C < width n C u ∧ width n C u < n-C+2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (input_angle hu d.size n).2.2.2
  unfold LeanLibrary.RootPetal.width
  constructor <;> linarith

theorem Data.panel : Panel Qzero univ (LeanLibrary.CriticalShot.angle n u) 1 l (width n C u) (Y u) (G u) :=
  d.motion.panel _ hu

theorem Data.multiplier :
    horn G u 0 = 0 ∧ HasDerivAt (horn G u) (turn u) 0 :=
  project_zero (d.motion.normal.normal _ hu) _

theorem Data.domain : ball (0:ℂ) (3/2) ⊆ LeanLibrary.LiftedHorn.domain (G u) (turn u) :=
  disk (d.motion.normal.normal _ hu) (d.small _ hu)

theorem Data.bound (hz : z ∈ ball (0:ℂ) (3/2)) :
    ‖horn G u z‖ ≤ 4374 := bounded (d.motion.normal.normal _ hu) (d.small _ hu) hz

omit hu in
theorem Data.analytic :
    AnalyticOnNhd ℂ (uncurry (horn G)) (ball (-1:ℂ) δ ×ˢ ball (0:ℂ) (3/2)) :=
  LeanLibrary.LiftedHorn.joint d.motion.normal (fun _ _ => (analyticAt_const.fun_mul analyticAt_id).cexp)
    d.small

omit hu in
theorem Data.sheet :
    Sheet (row n Y) (fun p => {z | p ∈ ball (-1:ℂ) δ ∧ z ∈ openStrip (n-C)}) :=
  physical_sheet d.motion d.angle

end LeanLibrary.RootPetal
