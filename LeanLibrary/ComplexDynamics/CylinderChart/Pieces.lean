module

public import LeanLibrary.ComplexDynamics.CylinderChart.Logarithms

/-! A finite local cover of the punctured collar from the three panels. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

variable {Q : Label → ℂ → ℂ}

theorem finite_label : Finite Label := by
  let e : Label → Option Bool := fun i =>
    match i with | .a => none | .b => some false | .c => some true
  apply Finite.of_injective e
  intro i k h
  cases i <;> cases k <;> simp_all [e]

attribute [instance] finite_label

theorem closed_cell (s : ℂ) (i : Label) : IsClosed (cell s i) := by
  have hh : IsClosed CubicLog.strip :=
    (isClosed_le (continuous_const (y := 1)) continuous_re).inter
      (isClosed_le continuous_re (continuous_const (y := 2)))
  have ht := isClosed_le (continuous_const (y := -13)) (height_continuous s)
  by_cases hi : i = .a
  · simp only [cell,hi,or_true,and_true]
    exact hh.inter ht
  simp only [cell,hi,or_false]
  exact hh.inter (ht.inter (isClosed_le (height_continuous s) (continuous_const (y := 13))))

theorem closed_graph (hs : Sign s) (i : Label) :
    IsClosed {p : ℂ × ℂ | p.1 ∈ cell s i ∧ panel s i p.1 = p.2} := by
  have hh := (closed_cell s i).preimage (continuous_fst (Y := ℂ))
  apply hh.isClosed_eq _ continuous_snd.continuousOn
  exact (panel_continuous hs i).comp continuous_fst.continuousOn (fun _ hx => hx.1)

abbrev Key := Label × Option Bool

def argument (s w z : ℂ) (k : Key) (x : ℂ) := coord s w z x + offset k.2

def piece (s w z : ℂ) (k : Key) :=
  {x | x ∈ punctured ∧ argument s w z k x ∈ cell s k.1 ∧ panel s k.1 (argument s w z k x) = x}

def formula (s w z : ℂ) (Q : Label → ℂ → ℂ) (k : Key) := Q k.1 ∘ argument s w z k

theorem arg_analytic (s w : ℂ) (hz : z ∈ punctured) (k : Key) :
    AnalyticAt ℂ (argument s w z k) z :=
  (coord_analytic s w hz).add analyticAt_const

theorem Atlas.pieces (a : Atlas s Q) (hz : z ∈ punctured)
    (hw : w ∈ CubicLog.strip) (he : mark s w ^ 2 = model z) :
    Pieces (descend s Q) z (piece s w z) (formula s w z Q) := by
  constructor
  · have hc : ContinuousAt (fun x => (coord s w z x).re) z :=
      continuous_re.continuousAt.comp (coord_analytic s w hz).continuousAt
    have hh : (coord s w z z).re ∈ Set.Ioo 0 3 := by
      rw [at_center hz];exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
    filter_upwards [punctured_open.mem_nhds hz,hc (isOpen_Ioo.mem_nhds hh)] with x hx hx'
    obtain ⟨i,v,hv,he'⟩ := ModelCollar.covered a.sign hx.1 hx.2
    have h : mark s v ^ 2 = mark s (coord s w z x) ^ 2 := by
      rw [coordinate_eq a.sign he hz hx,← panel_model a.sign i hv.1,he']
    obtain ⟨b,rfl⟩ := finite_shifts a.sign hv.1 hx' h
    exact ⟨(i,b),hx,hv,he'⟩
  · intro k hn
    have hc := (arg_analytic s w hz k).continuousAt.prodMk continuousAt_id
    have hh : (argument s w z k z,z) ∈
        {p : ℂ × ℂ | p.1 ∈ cell s k.1 ∧ panel s k.1 p.1 = p.2}ᶜ := fun h => hn ⟨hz,h⟩
    filter_upwards [hc ((closed_graph a.sign k.1).isOpen_compl.mem_nhds hh)]
      with x hx using fun hm => hx hm.2
  · exact fun _ _ h => a.represent h.2.1 h.1.1 h.2.2

theorem Atlas.continuous_descend (a : Atlas s Q) (hz : z ∈ punctured) :
    ContinuousAt (descend s Q) z := by
  obtain ⟨w,hw,he⟩ := ModelCollar.fundamental a.sign (ModelCollar.model_ne hz.1 hz.2)
  apply (a.pieces hz hw he).continuous
  intro k hk
  exact (a.continuous _ _ hk.2.1).comp
    (arg_analytic s w hz k).continuousAt.continuousWithinAt (fun _ hx => hx.2.1)

end LeanLibrary.CylinderChart
