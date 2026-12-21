module

public import LeanLibrary.ComplexDynamics.BinaryRayOrder.Base

/-! BinaryRayOrder — Interior. -/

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

theorem Base.left_child (h : Base L a b η p) (e : ChordLog E L) (hd : DirectDisk E)
    (ht : a < t) (ht' : t < child a b η false b)
    (hu : End L t y) (hn : direction y ≠ direction p)
    (hn' : direction y ≠ direction (p+1/2)) :
    (p:ℝ) < y ∧ y < p+1/2 := by
  obtain ⟨hl,hm,hr⟩ := h.intervals
  exact ⟨(ordered e hd h.first hu ht (by linarith [h.upper]) hn.symm).1,
    (ordered e hd hu h.left ht' (by linarith [h.upper]) hn').1⟩

theorem Base.right_child (h : Base L a b η p) (e : ChordLog E L) (hd : DirectDisk E)
    (ht : child a b η true a < t) (ht' : t < b)
    (hu : End L t y) (hn : direction y ≠ direction p)
    (hn' : direction y ≠ direction (p+1/2)) :
    (p:ℝ)+1/2 < y ∧ y < p+1 := by
  obtain ⟨hl,hm,hr⟩ := h.intervals
  have he : direction ((p:ℝ)+1) = direction p := by
    simpa using ExteriorSector.direction_periodic (p:ℝ) 1
  exact ⟨(ordered e hd h.right hu ht (by linarith [h.upper]) hn'.symm).1,
    (ordered e hd hu h.last ht' (by linarith [h.upper]) (by rwa [he])).1⟩

theorem Base.inside (h : Base L a b η p) (e : ChordLog E L) (hd : DirectDisk E)
    {i : Bool} (hs : s ∈ Ioo a b) (hx : x ∈ Ioo 0 1)
    (hu : End L (child a b η i s) ((p+x+m)/2)) :
    (m:ℝ) = p + digit i := by
  have h₀ : direction (((p:ℝ)+x+m)/2) ≠ direction p := by
    intro he
    obtain ⟨r,hr⟩ := same_direction he
    exact integer_gap hx.1 (by linarith [hx.2] : x < 0+1)
      (r:=2*r+p-m) (by push_cast;linarith)
  have h₁ : direction (((p:ℝ)+x+m)/2) ≠ direction (p+1/2) := by
    intro he
    obtain ⟨r,hr⟩ := same_direction he
    exact integer_gap hx.1 (by linarith [hx.2] : x < 0+1)
      (r:=2*r+p+1-m) (by push_cast;linarith)
  have ha := mul_lt_mul_of_pos_left hs.1 h.pos
  have hb := mul_lt_mul_of_pos_left hs.2 h.pos
  cases i
  · have hh := h.left_child e hd (hu:=hu)
      (by simp [child,endpoint];linarith) (by simp [child,endpoint];linarith) h₀ h₁
    have hh₁ : p-1 < m := by exact_mod_cast (show (p:ℝ)-1 < m by linarith [hx.2])
    have hh₂ : m < p+1 := by exact_mod_cast (show (m:ℝ) < p+1 by linarith [hx.1])
    rw [show m = p by omega]
    simp [digit]
  · have hh := h.right_child e hd (hu:=hu)
      (by simp [child,endpoint];linarith) (by simp [child,endpoint];linarith) h₀ h₁
    have hh₁ : p < m := by exact_mod_cast (show (p:ℝ) < m by linarith [hx.2])
    have hh₂ : m < p+2 := by exact_mod_cast (show (m:ℝ) < p+2 by linarith [hx.1])
    rw [show m = p+1 by omega]
    simp [digit]

end LeanLibrary.BinaryRayOrder
