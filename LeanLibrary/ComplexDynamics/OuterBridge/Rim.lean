module

public import LeanLibrary.ComplexDynamics.TransitArcs.Result

/-! Two transit arcs joined by a compact exterior path. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OuterBridge

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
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


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def rim (x : ℝ) : ℂ := 2*Complex.exp (x*I)

def rangeR : Set ℝ := Icc (-(Real.pi/2)) (Real.pi/2)

def lower (x : ℝ) := -axis x

def targets : Set ℂ := ((axis '' interval) ∪ (lower '' interval)) ∪ (rim '' rangeR)

theorem compact : IsCompact targets :=
  ((isCompact_Icc.image axis_cont).union (isCompact_Icc.image axis_cont.neg)).union
    (isCompact_Icc.image (by unfold rim;fun_prop))

theorem lower_mem {x : ℝ} (hx : x ∈ interval) : lower x ∈ X := by
  obtain ⟨hne,hp,hc,h⟩ := axis_mem hx
  have he : project (lower x) = project (axis x) := by simp [lower,project]
  have hi : (axis x).re = 0 := by simp [axis]
  rcases h with h|⟨h₁,h₂⟩
  · linarith
  exact ⟨neg_ne_zero.mpr hne,he ▸ hp,he ▸ hc,Or.inr
    ⟨by simpa only [lower,neg_im,ne_eq,neg_eq_zero] using h₁,he ▸ h₂⟩⟩

theorem norm_rim (x : ℝ) : ‖rim x‖ = 2 := by
  simp [rim,Complex.norm_exp]

theorem rim_mem {x : ℝ} (hx : x ∈ rangeR) : rim x ∈ X := by
  have hp : ‖project (rim x)‖ = 1 := by rw [project_norm,norm_rim];norm_num
  have hh : 0 ≤ (rim x).re := by
    simpa [rim,Complex.exp_re] using Real.cos_nonneg_of_mem_Icc hx
  have hn : rim x ≠ 0 := norm_pos_iff.mp (by rw [norm_rim];norm_num)
  refine ⟨hn,by linarith,?_,?_⟩
  · unfold RepellingDomain.clear
    linarith [re_le_norm (project (rim x)),
      show 0 ≤ Real.sqrt 3 * |(project (rim x)).im| by positivity]
  rcases hh.eq_or_lt with he|hl
  · exact Or.inr ⟨fun h => hn (Complex.ext he.symm h),by linarith⟩
  exact Or.inl hl

theorem targets_mem : targets ⊆ X :=
  union_subset (union_subset (image_subset_iff.mpr (fun _ hx => axis_mem hx))
    (image_subset_iff.mpr (fun _ hx => lower_mem hx))) (image_subset_iff.mpr (fun _ hx => rim_mem hx))

theorem endpoints : rim (-(Real.pi/2)) = lower 2 ∧ rim (Real.pi/2) = axis 2 := by
  have hh : (↑(Real.pi/2):ℂ)*I = (↑Real.pi:ℂ)/2*I := by push_cast;rfl
  have he := Complex.exp_pi_div_two_mul_I
  simp only [rim,lower,axis,ofReal_neg,ofReal_ofNat,neg_mul,Complex.exp_neg,hh,he]
  simp

end LeanLibrary.OuterBridge
