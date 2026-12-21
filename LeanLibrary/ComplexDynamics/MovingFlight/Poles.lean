module

public import LeanLibrary.ComplexDynamics.MarkedAtlas.Result

/-! An open parameter domain for every finite lifted flight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingFlight

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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

theorem moving_theta {ι : Type*} {l : Filter ι} {b y : ι → ℂ}
    (hb : Tendsto b l (𝓝 a)) (hy : Tendsto y l (𝓝 w)) (ha : a ≠ 0)
    (hD : 0 < D) (hw : w ∈ theta a D) : ∀ᶠ i in l, y i ∈ theta (b i) D := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  have he (k : ℤ) : r + D ≤ dist w ((k:ℂ)/a) := by
    refine (disjoint_ball_ball_iff hr hD).mp (Set.disjoint_left.mpr ?_)
    exact fun _ hx hz => hu hx (mem_iUnion.mpr ⟨k,hz⟩)
  have hc := hb.div_const a
  have ht := ((hc.mul hy).const_sub w).norm.add (hc.norm.mul_const D)
  have hs : ‖w - (a/a)*w‖ + ‖a/a‖ * D < r+D := by simpa [ha]
  filter_upwards [ht.eventually (gt_mem_nhds hs),hb.eventually (eventually_ne_nhds ha)]
    with i hi hn
  apply mem_interior_iff_mem_nhds.mpr
  have hh : ContinuousAt (fun z : ℂ => ‖w - (b i/a)*z‖ + ‖b i/a‖ * D) (y i) := by
    fun_prop
  filter_upwards [hh.eventually (gt_mem_nhds hi)] with z hz
  change ‖w - (b i/a)*z‖ + ‖b i/a‖ * D < r+D at hz
  intro hmem
  obtain ⟨k,hk⟩ := mem_iUnion.mp hmem
  have hid : (k:ℂ)/a = b i/a * (k/b i) := by field_simp
  have hb' : dist (b i/a*z) ((k:ℂ)/a) ≤ ‖b i/a‖ * D := by
    rw [hid,dist_eq_norm,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm];exact (mem_ball.mp hk).le)
      (norm_nonneg _)
  have h := (he k).trans (dist_triangle w (b i/a*z) _)
  rw [dist_eq_norm w _] at h
  exact hz.not_ge (h.trans (add_le_add_right hb' _))

end LeanLibrary.MovingFlight
