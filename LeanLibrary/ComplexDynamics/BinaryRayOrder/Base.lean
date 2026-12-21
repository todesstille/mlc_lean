module

public import LeanLibrary.ComplexDynamics.BinaryRayOrder.Intervals

/-! BinaryRayOrder — Base. -/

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

def endpoint (a b : ℝ) (i : Bool) := if i then b else a
def child (a b η : ℝ) (i : Bool) (x : ℝ) :=
  endpoint a b i + η * (x-endpoint a b i)
def digit (i : Bool) : ℝ := if i then 1 else 0

structure Frame (a b η : ℝ) : Prop where
  lower : a < b
  upper : b < a+1
  pos : 0 < η
  small : η < 1/2

structure Base (L : ℂ × ℂ → ℂ) (a b η : ℝ) (p : ℤ) : Prop extends Frame a b η where
  first : End L a p
  last : End L b (p+1)
  left : End L (child a b η false b) (p+1/2)
  right : End L (child a b η true a) (p+1/2)

theorem Frame.intervals (h : Frame a b η) :
    a < child a b η false b ∧ child a b η false b < child a b η true a ∧
    child a b η true a < b := by
  simp only [child,endpoint,Bool.false_eq_true,ite_true,ite_false]
  have hu := mul_pos h.pos (sub_pos.mpr h.lower)
  have hh := mul_lt_mul_of_pos_right h.small (sub_pos.mpr h.lower)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem initial (h : ChordLog E L) (hd : DirectDisk E) (hf : Frame a b η)
    (ha : Step L η a a) (hb : Step L η b b)
    (h₁ : Step L η (child a b η false b) b)
    (h₂ : Step L η (child a b η true a) a)
    (h₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), wire (rail L (child a b η false b) t) = -wire (rail L b t))
    (h₄ : ∀ᶠ t in 𝓝[>] (0:ℝ), wire (rail L (child a b η true a) t) = -wire (rail L a t)) :
    ∃ p, Base L a b η p := by
  have he := hf.small.trans (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨p,hp⟩ := ha.outer h hf.pos he
  obtain ⟨q,hq⟩ := hb.outer h hf.pos he
  obtain ⟨i,hi,_⟩ := h₁.child h hf.pos hq
  obtain ⟨j,hj,_⟩ := h₂.child h hf.pos hp
  have hi' := opposite hi hq h₃
  have hj' := opposite hj hp h₄
  rw [direction_integer] at hi' hj'
  obtain ⟨h₅,h₆,h₇⟩ := hf.intervals
  obtain ⟨hqp,hleft⟩ := middle h hd hp hq hi h₅ (h₆.trans h₇) hf.upper hi'
  have hright := (middle h hd hp hq hj (h₅.trans h₆) h₇ hf.upper hj').2
  exact ⟨p,hf,hp,hqp ▸ hq,hleft,hright⟩

end LeanLibrary.BinaryRayOrder
