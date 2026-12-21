module

public import LeanLibrary.ComplexDynamics.CylinderGerm.Panel

/-! Physical steps with a common landing representative and a strict time bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderGerm

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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

variable {p : PetalData f V} {F : ℂ → ℂ} {u₀ : ℂ}

def sectionPoint (p : PetalData f V) (x : ℂ) :=
  x ∈ p.region ∧ p.coord x ∈ CubicLog.strip

structure Step (p : PetalData f V) (s : ℂ) (F : ℂ → ℂ) (l : ℕ) (x y : ℂ) (n : ℕ) : Prop where
  positive : 0 < n
  clock : p.width + 1 - (p.coord x).re < n
  upper : (n:ℝ) ≤ p.width - 1 + l - (p.coord x).re
  path : Travel f V n x y
  germ : ∀ᶠ z in 𝓝 x, F (read p s z) = read p s (f^[n] z)

def HasSteps (p : PetalData f V) (s : ℂ) (F : ℂ → ℂ) (S : Set ℂ) (l : ℕ) :=
  ∀ x ∈ S, x ≠ 0 → ∃ y, sectionPoint p y ∧ read p s y = F x ∧
    ∀ u, sectionPoint p u → read p s u = x → ∃ n, Step p s F l u y n

theorem travel_add (h₁ : Travel f V n x y) (h₂ : Travel f V m y z) :
    Travel f V (n+m) x z := by
  refine ⟨by rw [Nat.add_comm,iterate_add_apply,h₁.endpoint,h₂.endpoint],?_⟩
  intro i hi
  by_cases h : i ≤ n
  · exact h₁.path _ h
  rw [show i = (i-n)+n by omega,iterate_add_apply,h₁.endpoint]
  exact h₂.path _ (by omega)

theorem prepend (hs : Sign s) (hx : sectionPoint p x) (hy : y ∈ p.region)
    (hr : 3 ≤ (p.coord y).re) (he : read p s y = read p s x)
    (hu : (p.coord y).re + 1 ≤ p.width)
    (ht : p.width + 1 < (p.coord y).re + l)
    (hf : Travel f V l y u₀)
    (hg : ∀ᶠ z in 𝓝 y, F (read p s z) = read p s (f^[l] z)) :
    ∃ n, Step p s F l x u₀ n := by
  obtain ⟨m,hm⟩ := reach_right hs hx.1 hy (by linarith [hx.2.2]) he
  have hc := congrArg Complex.re hm.1
  rw [add_re,natCast_re] at hc
  have hp : Travel f V m x y :=
    ⟨hm.2.1,fun j hj => ⟨p.domain (hm.2.2 j hj),fun e =>
      p.excludes ((show f^[j] x = 0 from e) ▸ hm.2.2 j hj)⟩⟩
  refine ⟨m+l,?_,by push_cast;linarith,by push_cast;linarith,travel_add hp hf,?_⟩
  · have hm' : 0 < (m:ℝ) := by linarith [hx.2.2]
    have : 0 < m := by exact_mod_cast hm'
    omega
  have hcont : Tendsto (f^[m]) (𝓝 x) (𝓝 y) := by
    rw [← hp.endpoint]
    exact (segment_analytic p.analytic (fun j hj => (hp.path j hj).1)).continuousAt
  filter_upwards [hcont.eventually hg,shift_read hs hx.1 hy hm] with z h₁ h₂
  rw [Nat.add_comm,iterate_add_apply,← h₂,h₁]

/-- Both signs. The landing point can be chosen before the input lift, so the
last landing in a periodic list also gives a legitimate starting point. -/
theorem steps {p : PetalData (twist h (turn a)) (source S a)}
    (d : Built h S a B l p) (hs : Sign s) :
    ∃ φ, ParabolicReturn.Normalized φ ∧
      let b := angle h a s
      renorm φ b 0 = 0 ∧ HasDerivAt (renorm φ b) (turn (-b)) 0 ∧
      HasSteps p s (renorm φ b) (region φ b) l := by
  obtain ⟨U,hu,_,hg⟩ := d.atlas
  obtain ⟨E,φ,hF,hφ,_⟩ := hg s hs
  refine ⟨φ,hφ.normal,hφ.jet.1,hφ.jet.2,?_⟩
  intro x hx hn
  obtain ⟨i,w,hw,hc,hz,he,hx',ht⟩ := hF.resolve hφ hx hn
  obtain ⟨⟨hy,hy'⟩,hv,hv'⟩ := locate hF d.width hu hw
  refine ⟨U w,⟨hv,by rw [hv'];exact hw.1⟩,?_,?_⟩
  · rw [read,hv'];exact hx'.symm
  intro u hsec hu'
  have hgerm := panel_germ hF d.width hu hφ hw hc (by rwa [← he])
  refine prepend hs hsec hy ?_ ?_ ?_ ?_ ht hgerm
  · rw [hy'];exact hz.1
  · rw [read,hy',hu'];exact he.symm
  · rw [hy'];linarith [hz.2,d.width]
  · rw [hy'];linarith [(before_after hF hw).2,d.width]

theorem Step.duration (d : Step p s F l x y n) (hx : sectionPoint p x) :
    p.width - 1 < (n:ℝ) ∧ (n:ℝ) ≤ p.width - 2 + l := by
  constructor <;> linarith [d.clock,d.upper,hx.2.1,hx.2.2]

end LeanLibrary.CylinderGerm
