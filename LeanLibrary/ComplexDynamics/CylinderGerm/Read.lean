module

public import LeanLibrary.ComplexDynamics.SectorAtlas.Result
public import LeanLibrary.ComplexDynamics.PeriodicLift.Result

/-! Both exponential projections of the same Abel coordinate. -/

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

variable {p : PetalData f V}

def read (p : PetalData f V) (s z : ℂ) := criticalValue * cylinder s (p.coord z)

theorem read_bottom (p : PetalData f V) : read p (-1) = project p := by
  funext z; simp [read,project,cylinder,CylinderProjection.factor]

theorem read_mark (p : PetalData f V) (hs : Sign s) : read p s criticalValue = criticalValue := by
  have he : cylinder s 1 = cylinder s 0 :=
    (cylinder_eq hs).mpr (Or.inr ⟨1,by simp⟩)
  rw [read,p.normalize,he]
  simp [cylinder,CylinderProjection.factor]

theorem regular (hs : Sign s) (hz : z ∈ p.region) :
    AnalyticAt ℂ (read p s) z ∧ deriv (read p s) z ≠ 0 := by
  have hc := p.holomorphic z hz
  have hk := mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) (neg_ne_zero.mpr (sign_ne hs))
  have hd := (hc.differentiableAt.hasDerivAt.const_mul (-kappa * -s)).cexp.const_mul criticalValue
  refine ⟨analyticAt_const.fun_mul ((analyticAt_const.fun_mul hc).cexp),?_⟩
  have he : deriv (read p s) z =
      criticalValue * (Complex.exp (-kappa * -s * p.coord z) *
        (-kappa * -s * deriv p.coord z)) := hd.deriv
  rw [he]
  exact mul_ne_zero (by norm_num [criticalValue]) (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero hk (coord_regular p hz)))

theorem read_inv (hw : w ∈ FatouStrip.band p.width) (s : ℂ) :
    read p s (p.inv w) = criticalValue * cylinder s w := by
  rw [read,p.right hw]

theorem reach_right (hs : Sign s) (ha : x ∈ p.region) (hy : y ∈ p.region)
    (hl : (p.coord x).re ≤ (p.coord y).re) (he : read p s y = read p s x) :
    ∃ m : ℕ, Shift p x y m := by
  have hc : criticalValue ≠ 0 := by norm_num [criticalValue]
  have hv := (cylinder_eq hs).mp (mul_left_cancel₀ hc he)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, p.coord y = p.coord x + m := by
    rcases hv with ⟨m,hm⟩|⟨m,hm⟩
    · have h := congrArg Complex.re hm
      rw [sub_re,natCast_re] at h
      have hz : (m:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h₀ : m = 0 := by exact_mod_cast hz
      exact ⟨0,by simpa [h₀] using hm⟩
    exact ⟨m,(eq_sub_iff_add_eq.mp hm).symm⟩
  have hb : p.coord x + m ∈ FatouStrip.band p.width := hm ▸ p.maps hy
  obtain ⟨hp,hd⟩ := strip_orbit p ha hb
  have hx := p.left (hp m le_rfl)
  rw [hd m le_rfl] at hx
  exact ⟨m,shift_endpoint p hy hm hx.symm hp⟩

theorem shift_read (hs : Sign s) (hx : x ∈ p.region) (hy : y ∈ p.region)
    (hd : Shift p x y m) :
    ∀ᶠ z in 𝓝 x, read p s (f^[m] z) = read p s z := by
  have hw : p.coord x + m ∈ FatouStrip.band p.width := hd.1 ▸ p.maps hy
  have hc : ContinuousAt (fun z ↦ p.coord z + (m : ℂ)) x :=
    (p.holomorphic x hx).continuousAt.add continuousAt_const
  filter_upwards [p.openRegion.eventually_mem hx,
    hc.eventually_mem ((band_geometry p.width).1.mem_nhds hw)] with z hz hz'
  exact congrArg (criticalValue * ·) ((cylinder_eq hs).mpr
    (Or.inr ⟨m,by rw [(strip_orbit p hz hz').2 m le_rfl,add_sub_cancel_right]⟩))

end LeanLibrary.CylinderGerm
