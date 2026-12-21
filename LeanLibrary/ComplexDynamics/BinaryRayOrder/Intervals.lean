module

public import LeanLibrary.ComplexDynamics.RayScalingEnds.Result

/-! Read both exterior vertices and recover all binary endpoint addresses. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BinaryRayOrder

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t x y : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ} {m : ℤ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {p q : ℤ} {s : ℝ}

theorem integer_gap (h : x < y) (h' : y < x+1) {r : ℤ} (he : y-x = r) : False := by
  have ha : (0:ℤ) < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have hb : r < 1 := by exact_mod_cast (show (r:ℝ) < 1 by linarith)
  omega

theorem same_direction (h : direction x = direction y) : ∃ r : ℤ, x-y = r := by
  have he (t : ℝ) : wire (loc 0 t) = direction t := by
    simp [wire_ray, radiusPoint]
  obtain ⟨r,hr⟩ := wire_diff.mp ((he x).trans (h.trans (he y).symm))
  have hs := congrArg Complex.im hr
  simp at hs
  exact ⟨r,by linarith⟩

theorem opposite (h₁ : End L a x) (h₂ : End L b y)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), wire (rail L a t) = -wire (rail L b t)) :
    direction x ≠ direction y := by
  have hg (r t) (h : End L r t) :
      Tendsto (fun u => wire (rail L r u)) (𝓝[>] 0) (𝓝 (direction t)) := by
    have ht := ((show Continuous wire by unfold wire;fun_prop).tendsto _).comp h
    rw [wire_ray,loc_re,loc_im,mul_zero,radiusPoint,neg_zero,Real.exp_zero,ofReal_one,mul_one] at ht
    exact ht
  have he := tendsto_nhds_unique_of_eventuallyEq (hg _ _ h₁) (hg _ _ h₂).neg h
  intro hi
  rw [hi] at he
  have hx : direction y = 0 := by linear_combination (1/2:ℂ)*he
  exact one_ne_zero ((direction_norm y).symm.trans (by rw [hx,norm_zero]))

theorem middle {r : ℤ} (h : ChordLog E L) (hd : DirectDisk E)
    (ha : End L a p) (hb : End L b q) (hs : End L s (((m:ℝ)+(r:ℤ))/2))
    (h₁ : a < s) (h₂ : s < b) (h₃ : b < a+1)
    (hne : direction (((m:ℝ)+(r:ℤ))/2) ≠ 1) :
    (q:ℝ) = p+1 ∧ End L s (p+1/2) := by
  have h₄ := ordered h hd ha hs h₁ (by linarith) (by rwa [direction_integer,ne_comm])
  have h₅ := ordered h hd hs hb h₂ (by linarith) (by rwa [direction_integer])
  have hq : p < q := by exact_mod_cast (show (p:ℝ) < q by linarith)
  have hq' : q < p+2 := by exact_mod_cast (show (q:ℝ) < p+2 by linarith)
  have hj : 2*p < m+r := by exact_mod_cast (show 2*(p:ℝ) < m+r by linarith)
  have hk : m+r < 2*p+2 := by exact_mod_cast (show (m:ℝ)+r < 2*p+2 by linarith)
  have ht : (m:ℝ)+r = 2*p+1 := by exact_mod_cast (show m+r = 2*p+1 by omega)
  refine ⟨by exact_mod_cast (show q = p+1 by omega),?_⟩
  rwa [show (p:ℝ)+1/2 = (m+r:ℝ)/2 by linarith]

end LeanLibrary.BinaryRayOrder
