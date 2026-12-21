module

public import LeanLibrary.ComplexDynamics.TrapezoidIntegral.Result

/-! Green formula on graph trapezoids via both directional identities. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TrapezoidGreen

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
variable {a b d l x y : ℝ} {F G : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

open LeanLibrary.TrapezoidIntegral

def slope (d y : ℝ) : ℝ := d+(-2*d)*y
def dx (d y : ℝ) : ℂ := 1+slope d y • I
def dy (d l x : ℝ) : ℂ := width d l x • I
def mixed (d : ℝ) := (-2*d) • I

theorem low_diff (d l x : ℝ) : HasDerivAt (low d l) d x := by
  simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul d).add_const l)

theorem width_diff (d l x : ℝ) : HasDerivAt (width d l) (-2*d) x := by
  have he := ((low_diff d l x).const_sub 1).sub (low_diff d l x)
  rw [show -d-d = -2*d by ring] at he
  exact he

theorem dx_diff (d y : ℝ) : HasDerivAt (dx d) (mixed d) y := by
  have he := ((((hasDerivAt_id' y).const_mul (-2*d)).const_add d).ofReal_comp.mul_const I).const_add 1
  simpa only [mul_one,← Complex.real_smul] using! he

theorem dy_diff (d l x : ℝ) : HasDerivAt (dy d l) (mixed d) x := by
  simpa only [← Complex.real_smul] using! (width_diff d l x).ofReal_comp.mul_const I

theorem first (d l x y : ℝ) : HasDerivAt (fun x => line d l x y) (dx d y) x := by
  have hh := (low_diff d l x).add ((width_diff d l x).mul_const y)
  have he := (hasDerivAt_id' x).ofReal_comp.add (hh.ofReal_comp.mul_const I)
  simp only [line,Complex.mk_eq_add_mul_I,dx,slope,Complex.real_smul]
  rw [Complex.ofReal_one] at he
  exact he

theorem second (d l x y : ℝ) : HasDerivAt (line d l x) (dy d l x) y := by
  have hh := (((hasDerivAt_id' y).const_mul (width d l x)).const_add (low d l x))
  have he := (hh.ofReal_comp.mul_const I).const_add (x:ℂ)
  unfold line dy
  simp only [Complex.mk_eq_add_mul_I,Complex.real_smul]
  rw [mul_one] at he
  exact he

def P (d l : ℝ) (F : ℂ → ℂ) (z : ℂ) := F (frame d l z) * dx d z.im
def Q (d l : ℝ) (F : ℂ → ℂ) (z : ℂ) := F (frame d l z) * dy d l z.re
def Py (d l : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  fderiv ℝ F (frame d l z) (dy d l z.re) * dx d z.im + F (frame d l z) * mixed d
def Qx (d l : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  fderiv ℝ F (frame d l z) (dx d z.im) * dy d l z.re + F (frame d l z) * mixed d

theorem vertical (hf : DifferentiableAt ℝ F (line d l x y)) :
    HasDerivAt (fun t => P d l F ⟨x,t⟩) (Py d l F ⟨x,y⟩) y :=
  (hf.hasFDerivAt.comp_hasDerivAt y (second d l x y)).mul (dx_diff d y)

theorem horizontal (hf : DifferentiableAt ℝ F (line d l x y)) :
    HasDerivAt (fun t => Q d l F ⟨t,y⟩) (Qx d l F ⟨x,y⟩) x :=
  (hf.hasFDerivAt.comp_hasDerivAt x (f := fun t => line d l t y) (first d l x y)).mul
    (dy_diff d l x)

theorem curl (d l : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    Qx d l F z - Py d l F z =
      (width d l z.re:ℂ) * (2*I*conjWirtingerDeriv F (frame d l z) 1) := by
  simp only [Qx,Py,dx,dy,map_add,map_smul]
  simp only [conjWirtingerDeriv_apply,smul_eq_mul,
    mul_one,Complex.real_smul]
  ring_nf
  simp [Complex.I_sq,sub_eq_add_neg]

end LeanLibrary.TrapezoidGreen
