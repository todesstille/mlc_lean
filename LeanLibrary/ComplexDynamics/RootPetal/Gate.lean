module

public import LeanLibrary.ComplexDynamics.RootPetal.Data

/-! RootPetal — Gate. -/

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

def advance (n m : ℕ) (u z : ℂ) := (quadraticMap (plane n u))^[m] z

def gate (n : ℕ) (C δ : ℝ) (u : ℂ) :=
  {z | u ∈ ball (-1:ℂ) δ ∧ z ∈ openStrip (n-C)}

def clock (n m : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (u z : ℂ) :=
  invFunOn (row n Y u) (gate n C δ u) (advance n m u z) - m

def printMark (n m : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (u z : ℂ) :=
  turn (clock n m C δ Y u z)

def ready (n l m : ℕ) (C δ : ℝ) (Y : ℂ → ℂ → ℂ) (u z : ℂ) :=
  ∃ w ∈ gate n C δ u, w.re+l < n-C ∧ row n Y u w = advance n m u z

variable {m : ℕ} (d : Data n l C δ Y G)
include d

theorem Data.parameter (hu : u ∈ ball (-1:ℂ) δ) : AnalyticAt ℂ (plane n) u := by
  have hh : AnalyticAt ℂ (fun q => turn (LeanLibrary.CriticalShot.angle n q)) u :=
    (analyticAt_const.fun_mul (d.angle u hu)).cexp
  exact (hh.div_const).fun_sub ((hh.pow 2).div_const)

theorem Data.advance_analytic (hu : u ∈ ball (-1:ℂ) δ) (z : ℂ) (m : ℕ) :
    AnalyticAt ℂ (uncurry (advance n m)) (u,z) := by
  induction m with
  | zero => exact analyticAt_snd
  | succ m ih =>
    have ha : AnalyticAt ℂ (plane n ∘ (@Prod.fst ℂ ℂ)) (u,z) :=
      (d.parameter hu).comp analyticAt_fst
    change AnalyticAt ℂ (fun q : ℂ × ℂ => (quadraticMap (plane n q.1))^[m+1] q.2) (u,z)
    simp only [iterate_succ_apply',quadraticMap]
    exact (ih.pow 2).fun_add ha

theorem Data.value (hw : w ∈ gate n C δ u) (he : row n Y u w = advance n m u z) :
    clock n m C δ Y u z = w-m := by
  rw [clock,gate,← he,(d.sheet.injective _).leftInvOn_invFunOn hw]

theorem Data.read (h : ready n l m C δ Y u z) :
    reads (LeanLibrary.CriticalShot.angle n u) (Y u) (width n C u) l z (clock n m C δ Y u z) := by
  obtain ⟨w,hw,hb,he⟩ := h
  refine ⟨m,?_⟩
  rw [d.value hw he,sub_add_cancel]
  exact ⟨hw.2.1.le,by linarith [(d.width_bound hw.1).1],he.symm⟩

theorem Data.clock_analytic (h : ready n l m C δ Y u z) :
    AnalyticAt ℂ (uncurry (clock n m C δ Y)) (u,z) := by
  obtain ⟨w,hw,_,he⟩ := h
  have hh := sheet_analytic (inverse_sheet d.sheet)
    (p := u) (x := advance n m u z) ⟨w,hw,he⟩
  exact (hh.comp (f := fun q : ℂ × ℂ => (q.1,advance n m q.1 q.2))
    (analyticAt_fst.prod (d.advance_analytic hw.1 z m))).fun_sub analyticAt_const

theorem Data.mark_analytic (h : ready n l m C δ Y u z) :
    AnalyticAt ℂ (uncurry (printMark n m C δ Y)) (u,z) :=
  (analyticAt_const.fun_mul (d.clock_analytic h)).cexp

end LeanLibrary.RootPetal
