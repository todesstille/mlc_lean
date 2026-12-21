module

public import LeanLibrary.ComplexDynamics.CompactDiagram.Panels

/-! Deep physical sections have a fixed square root and controlled reciprocal time. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactDiagram

open LeanLibrary.ParabolicReturn LeanLibrary.PerturbedAtlas

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {f g : ℂ → ℂ} {z w u v x y s t : ℂ} {r b H : ℝ} {S K : Set ℂ}
variable {A j G J : ℂ → ℂ} {i k : Label} {n m : ℕ} {P : Label → ℂ → ℂ}

/-- The extra iterate gives both the point and its immediate image a fixed sign. -/
def start (j g G J : ℂ → ℂ) (s : ℂ) (n : ℕ) (i : Label) (w : ℂ) :=
  (g^[n+1] (lift j g G J s i w))^2

def depth (n : ℕ) := n+3

def deep (f : ℂ → ℂ) (l : ℕ) (x : ℂ) :=
  l/3 < (coeff f * x)⁻¹.re ∧ ‖(coeff f * x)⁻¹‖ < 5*l

theorem signs (hk : IsCompact K) (hi : K ⊆ X) :
    ∀ᶠ n in atTop, ∀ {f S g}, Branch f S g → ∀ u ∈ K,
      0 < (g^[n] u).re ∧ 0 < (g^[n+1] u).re ∧ deep f (depth n) ((g^[n+1] u)^2) := by
  obtain ⟨C,hC,h⟩ := linear_escape hk hi
  obtain ⟨B,hB⟩ := linear_time hk hi
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C+300)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6*B+10))] with n hn ht f S g hg u hu
  have ha (m : ℕ) (hm : n ≤ m) : 0 < (g^[m] u).re := by
    rcases (hg.maps.iterate m (hi hu)).2.2.2 with he|he
    · exact he
    linarith [(h hg u hu m).1,(abs_le.mp (abs_re_le_norm (project (g^[m] u)))).1,
      he.2,show (n:ℝ) ≤ m by exact_mod_cast hm]
  refine ⟨ha n le_rfl,ha _ (by omega),?_⟩
  change ((depth n:ℕ):ℝ)/3 < (time f (g^[n+1] u)).re ∧ ‖time f (g^[n+1] u)‖ < 5*depth n
  have hl := hB hg u hu (n+1)
  have he := (h hg u hu (n+1)).2
  simp only [depth,Nat.cast_succ] at hl he ⊢
  constructor <;> linarith [time_norm hg.based.base (g^[n+1] u)]

theorem square_inj (hu : 0 < u.re) (hv : 0 < v.re) : u^2 = v^2 ↔ u = v := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh|hh
  · exact hh
  rw [hh,neg_re] at hu
  linarith

theorem iterate_analytic (hg : Branch f S g) (hu : u ∈ X) (n : ℕ) : AnalyticAt ℂ (g^[n]) u := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ']
    exact (hg.analytic _ (hg.maps.iterate n hu)).comp ih

variable (d : Charts f S A j g G J) (hs : Sign s)

include d hs in
theorem start_continuous (n : ℕ) (i : Label) :
    ContinuousOn (start j g G J s n i) (cell s i) := by
  intro w hw
  exact ((iterate_analytic d.inverse.branch (lift_mem d hs hw) (n+1)).continuousAt.comp_continuousWithinAt
    (f := lift j g G J s i) (continuous_lift d hs i w hw)).pow 2

include d hs in
theorem start_analytic (n : ℕ) (i : Label) (hw : w ∈ cell s i) (hn : w ≠ 1) (hm : w ≠ 2) :
    AnalyticWithinAt ℂ (start j g G J s n i) (cell s i) w :=
  ((iterate_analytic d.inverse.branch (lift_mem d hs hw) (n+1)).comp_analyticWithinAt
    (f := lift j g G J s i) (regular_lift d hs i hw hn hm)).pow 2

end LeanLibrary.CompactDiagram
