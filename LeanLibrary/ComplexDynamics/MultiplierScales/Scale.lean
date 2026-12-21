module

public import LeanLibrary.ComplexDynamics.SchlichtDiskBounds.Result

/-! Part I, §3. Physical root scales of all the prefixes of a signed word. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MultiplierScales

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.FirstDiskChord LeanLibrary.RotationSheets LeanLibrary.SchlichtDiskBounds
open LeanLibrary.FixedCopyStart LeanLibrary.MarkContinuation LeanLibrary.ParentLogExpansion
variable {x : ℂ} {α : ℚ}

def chart (D : ℕ → ℂ → ℂ) (i : ℕ) := param ∘ D i

def scale (D : ℕ → ℂ → ℂ) (i : ℕ) := ‖deriv (chart D i) 0‖

theorem regular (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i ≤ n) : Disk (chart D i) 0 (targetR δ) :=
  ⟨target_pos e.regime.1.pos,
    fun _ hz => (param_analytic _).comp ((d.charts _ hin).node.analytic _ hz),
    parameter_injective h d hw e hi hin⟩

theorem scale_pos (h : FromMain θ (H,r)) (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K)
    (hi : 0 < i) (hin : i ≤ n) : 0 < scale D i :=
  (regular h d hw e hi hin).center

/-- This includes the first transition from the main cardioid. -/
theorem derivative_formula (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K) (hi : i < n) :
    deriv (chart D (i+1)) 0 = -deriv (chart D i) (θ i) / ((θ i).den:ℂ)^2 := by
  obtain ⟨b,g,hg,ht,he⟩ := (d.next i hi).inverse
  obtain ⟨_,_,h₀,h₁⟩ := inverse_data hg
  have ha := (hw _ hi).2.2
  have h₂ : HasDerivAt (fractions (w i)) (((θ i).den:ℂ)^2)⁻¹ (g 0) := by
    rw [h₀,← ha]
    exact BlockFraction.derivative (hw.valid e.large hi)
  have hc : AnalyticAt ℂ (chart D i) (θ i) :=
    (param_analytic _).comp ((d.charts _ hi.le).node.analytic _ (hw.short_angle e hi))
  have hb : (fractions (w i) ∘ g) 0 = (θ i:ℂ) := ht.base.trans (congrArg (fun q : ℚ => (q:ℂ)) ha)
  have hd := hc.differentiableAt.hasDerivAt
  rw [← hb] at hd
  rw [show chart D (i+1) = chart D i ∘ (fractions (w i) ∘ g) by unfold chart;rw [he];rfl,
      (hd.comp 0 (h₂.comp 0 h₁)).deriv,hb,div_eq_mul_inv]
  ring

theorem scale_formula (d : Tower H θ w D δ n)
    (hw : Blocks K θ w n) (e : RotationTree.Setup C l μ δ K) (hi : i < n) :
    scale D (i+1) * ((θ i).den:ℝ)^2 = ‖deriv (chart D i) (θ i)‖ := by
  have hn : (0:ℝ) < (θ i).den := by exact_mod_cast (θ i).den_pos
  rw [scale,derivative_formula d hw e hi,norm_div,norm_neg,norm_pow,norm_natCast,
    div_mul_cancel₀ _ (by positivity)]

end LeanLibrary.MultiplierScales
