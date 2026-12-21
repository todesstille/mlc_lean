module

public import LeanLibrary.ComplexDynamics.TrapezoidGreen.Projected

/-! TrapezoidGreen — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidGreen

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

def along (F : ℂ → ℂ) (d l a b : ℝ) :=
  ∫ x in a..b, F (bottom d l x) * ((1:ℂ)+d • I)

def across (F : ℂ → ℂ) (x u v : ℝ) :=
  ∫ y in u..v, F ⟨x,y⟩ * I

def boundary (F : ℂ → ℂ) (d l a b : ℝ) :=
  along F d l a b - along F (-d) (1-l) a b +
    (across F b (low d l b) (high d l b) - across F a (low d l a) (high d l a))

theorem reverse (d l x : ℝ) : top d l x = bottom (-d) (1-l) x := by
  simp only [top,bottom,high,low,Complex.mk.injEq,true_and]
  ring

theorem fiber (F : ℂ → ℂ) (d l x : ℝ) :
    (∫ y in (0:ℝ)..1, Q d l F ⟨x,y⟩) = across F x (low d l x) (high d l x) := by
  unfold across
  rw [← TrapezoidIntegral.fiber (fun z => F z * I)]
  exact intervalIntegral.integral_congr fun y _ => by
    simp only [Q,frame,dy,Complex.real_smul];ring

theorem smooth (h : Valid d l a b) (ho : IsOpen U) (hu : trapezoid d l a b ⊆ U)
    (hf : ContDiffOn ℝ 1 F U) :
    boundary F d l a b = 2*I * ∫ z in trapezoid d l a b, conjWirtingerDeriv F z 1 := by
  have hc := hf.continuousOn.mono hu
  have hp (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun x => P d l F ⟨x,y⟩) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.1]
    have hh : Continuous (fun x => line d l x y) :=
      continuous_iff_continuousAt.mpr fun x => (first d l x y).continuousAt
    exact (hc.comp hh.continuousOn (fun x hx =>
      maps h (x := (⟨x,y⟩:ℂ)) (box_mem.mpr ⟨hx,hy⟩))).mul (continuousOn_const (c := dx d y))
  have hq (x : ℝ) (hx : x ∈ Icc a b) :
      IntervalIntegrable (fun y => Q d l F ⟨x,y⟩) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hh : Continuous (line d l x) :=
      continuous_iff_continuousAt.mpr fun y => (second d l x y).continuousAt
    exact (hc.comp hh.continuousOn (fun y hy =>
      maps h (x := (⟨x,y⟩:ℂ)) (box_mem.mpr ⟨hx,hy⟩))).mul (continuousOn_const (c := dy d l x))
  rw [← projected h ho hu hf,intervalIntegral.integral_sub
      (hp 0 (left_mem_Icc.mpr zero_le_one)) (hp 1 (right_mem_Icc.mpr zero_le_one)),
    intervalIntegral.integral_sub (hq b (right_mem_Icc.mpr h.1)) (hq a (left_mem_Icc.mpr h.1)),
    fiber,fiber]
  have h₀ (x : ℝ) : P d l F ⟨x,0⟩ = F (bottom d l x) * ((1:ℂ)+d • I) := by
    simp [P,frame,TrapezoidIntegral.left,dx,slope]
  have h₁ (x : ℝ) : P d l F ⟨x,1⟩ = F (bottom (-d) (1-l) x) * ((1:ℂ)+(-d) • I) := by
    simp only [P,frame,TrapezoidIntegral.right,reverse,dx,slope,show d+(-2*d)*1 = -d by ring]
  simp only [h₀,h₁,boundary,along]

end LeanLibrary.TrapezoidGreen
