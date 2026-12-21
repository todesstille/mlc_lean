module

public import LeanLibrary.ComplexDynamics.DelayedRayTargets.Delay

/-! DelayedRayTargets — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DelayedRayTargets



open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds LeanLibrary.SideRectangles
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

/-- Analytic, injective lifts on arbitrary convex windows of finite
angular width. The original iterate and the chosen log lift stay fixed. -/
theorem wide (h : ExteriorChart c G) (hc : c ∈ filled c) (hu : u ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hp : 0 < p) (ho : IsOpen U) (hh : Convex ℝ U) (hs : U ⊆ OrderedExteriorLift.half)
    (hw : ∀ z ∈ U, ∀ w ∈ U, |z.im-w.im| < (2:ℝ)^k)
    (hx : x ∈ U) (hz : Hits c p M V z m (point G x)) :
    ∃ B, Sheet c p M V U (point G) m B ∧ InjOn B U ∧ B x = z := by
  have hk : k ≤ m+k*p := (Nat.le_mul_of_pos_right k hp).trans (Nat.le_add_left _ _)
  obtain ⟨i,hi⟩ := earlier h (hs hx) hk hv hm hz
  have ht := target h hc ho hh ⟨x,hx⟩ hs hw i
  have he (w) (hm' : w ∈ U) :
      point G (retreat k i w) ≠ (quadraticMap c)^[m+k*p-k] u := by
    intro he
    exact outside_iff.mp (exterior h (positive (hs hm') k i))
      (he.symm ▸ (filled_iter_iff c u _).mpr hu)
  obtain ⟨D,hd,hx'⟩ := StabilizedBranches.extend ht hx hv hm he hi
  refine ⟨_,shifted D k h hs hk hd,fun x hx y hy he =>
    hd.injective ht.injective hx hy (add_right_cancel he),?_⟩
  rw [hx',sub_add_cancel]

def band (r : ℝ) : Set ℂ := {z | 0 < z.re ∧ -r < z.im ∧ z.im < r}

theorem convex (r : ℝ) : Convex ℝ (band r) :=
  (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

theorem opened (r : ℝ) : IsOpen (band r) :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

theorem strip (h : ExteriorChart c G) (hc : c ∈ filled c) (hu : u ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hp : 0 < p) (hx : x ∈ band r) (hz : Hits c p M V z m (point G x)) :
    ∃ B, Sheet c p M V (band r) (point G) m B ∧ InjOn B (band r) ∧ B x = z := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*r) (by norm_num : (1:ℝ) < 2)
  refine wide (k:=k) h hc hu hv hm hp (opened _) (convex _) (fun _ hz => hz.1) ?_ hx hz
  intro u hu v hv
  obtain ⟨a,b⟩ := hu.2
  obtain ⟨c,d⟩ := hv.2
  rw [abs_lt]
  constructor <;> linarith

end LeanLibrary.DelayedRayTargets
