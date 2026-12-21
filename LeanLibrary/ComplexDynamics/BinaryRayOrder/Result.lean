module

public import LeanLibrary.ComplexDynamics.BinaryRayOrder.Interior

/-! BinaryRayOrder — Result. -/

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

theorem unique {y : ℝ} (h : End L s x) (h' : End L s y) : x = y := by
  simpa only [loc_im] using congrArg Complex.im (tendsto_nhds_unique h h')

theorem Base.endpoint (h : Base L a b η p) (i j : Bool) :
    End L (child a b η i (BinaryRayOrder.endpoint a b j))
      ((p:ℝ)+(digit j+digit i)/2) := by
  cases i <;> cases j
  · simpa [BinaryRayOrder.endpoint,digit,child] using h.first
  · simpa [BinaryRayOrder.endpoint,digit] using h.left
  · simpa [BinaryRayOrder.endpoint,digit] using h.right
  · simp only [child,BinaryRayOrder.endpoint,digit,ite_true,sub_self,mul_zero,add_zero]
    norm_num
    exact h.last

theorem Base.decode (h : Base L a b η p) (e : ChordLog E L) (hd : DirectDisk E)
    {i : Bool} (hs : s ∈ Icc a b) (hx : x ∈ Icc 0 1)
    (hx₀ : x = 0 → s = a) (hx₁ : x = 1 → s = b)
    (hu : End L s (p+x))
    (he : Step L η (child a b η i s) s) :
    End L (child a b η i s) ((p:ℝ)+(x+digit i)/2) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 2*rail L (child a b η i s) (η*t) =
      rail L s t + (p+digit i:ℝ)*I := by
  obtain ⟨m,hm,hw⟩ := he.child e h.pos hu
  have hm' : (m:ℝ) = p + digit i := by
    rcases hs.1.eq_or_lt with rfl|hl
    · have h₀ : x = digit false := by simp [digit];linarith [unique hu h.first]
      have h' := h.endpoint i false
      rw [← h₀] at h'
      linarith [unique hm h']
    rcases hs.2.eq_or_lt with rfl|hr
    · have h₁ : x = digit true := by simp [digit];linarith [unique hu h.last]
      have h' := h.endpoint i true
      rw [← h₁] at h'
      linarith [unique hm h']
    rcases hx.1.eq_or_lt with h₀|hx'
    · exact (hl.ne (hx₀ h₀.symm).symm).elim
    rcases hx.2.eq_or_lt with h₁|hx''
    · exact (hr.ne (hx₁ h₁)).elim
    exact h.inside e hd ⟨hl,hr⟩ ⟨hx',hx''⟩ hm
  refine ⟨?_,?_⟩
  · rw [show (p:ℝ)+(x+digit i)/2 = (p+x+m)/2 by linarith]
    exact hm
  · rw [← hm',ofReal_intCast]
    exact hw

end LeanLibrary.BinaryRayOrder
