module

public import LeanLibrary.ComplexDynamics.DeepRayWindows.Result

/-! Remove the whole-turn ambiguity on every sufficiently deep closed window. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ClosedWindowDigits

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {p q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D V : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

open LeanLibrary.DeepRayWindows

/-- Each iterated left endpoint remains a left endpoint at arbitrarily
large depths by appending zero digits. -/
theorem pad (a b : ℝ) (m k : ℕ) (w : Fin n → Bool) :
    ∃ j ≥ k, ∃ w' : Fin j → Bool, pullWord a b m w' a = pullWord a b m w a := by
  induction n generalizing k with
  | zero =>
    refine ⟨k,le_rfl,fun _ => false,?_⟩
    rw [pullWord]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pullWord]
      simp only [pullAngle,Bool.false_eq_true,ite_false,ih,sub_self,zero_div,add_zero]
  | succ n ih =>
    obtain ⟨j,hj,w',hw⟩ := ih k (fun i => w i.succ)
    refine ⟨j+1,by omega,Fin.cons (w 0) w',?_⟩
    simp only [pullWord,Fin.cons_zero,Fin.cons_succ,hw]

variable (h : Data c e a b m x y r U D V H)
include h

theorem left_step (hl : ChordLog (diskTransfer c e H) L) (w : Fin n → Bool) (i : Bool) :
    Step L (shoulderLevel (m+1))
      (child a b (shoulderLevel (m+1)) i (pullWord a b m w a)) (pullWord a b m w a) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (DeepRayWindows.uniform h hl zero_le_one)
  obtain ⟨j,hj,w',hw⟩ := pad a b m k w
  have hh := hk j hj w' i a (left_mem_Icc.mpr h.frame.lower.le)
  rw [← hw,child_eq]
  have hu := shoulder_pos (m+1)
  have he := scale (inv_pos.mpr (pow_pos hu j))
  filter_upwards [he.eventually (Ioc_mem_nhdsGT zero_lt_one)] with t ht
  have hf := hh _ ht
  rwa [pow_succ' _ j,mul_assoc,mul_inv_cancel_left₀ (by positivity : shoulderLevel (m+1)^j ≠ 0)] at hf

theorem address (hl : ChordLog (diskTransfer c e H) L)
    (hb : Base L a b (shoulderLevel (m+1)) p) (w : Fin n → Bool) :
    ∃ z ∈ Ico (0:ℝ) 1, (z = 0 → pullWord a b m w a = a) ∧
      End L (pullWord a b m w a) (p+z) := by
  induction n with
  | zero =>
    exact ⟨0,left_mem_Ico.mpr zero_lt_one,fun _ => rfl,by rw [add_zero];exact hb.first⟩
  | succ n ih =>
    let w' := fun i : Fin n => w i.succ
    obtain ⟨z,hz,h₀,he⟩ := ih w'
    have hw := word_maps h.wake w' (left_mem_Icc.mpr hb.lower.le)
    have hh := (hb.decode hl h.direct hw (Ico_subset_Icc_self hz) h₀
      (fun he => (hz.2.ne he).elim) he (left_step h hl w' (w 0))).1
    rw [child_eq] at hh
    refine ⟨(z + digit (w 0))/2,?_,?_,hh⟩
    · cases w 0 <;> simp only [digit,Bool.false_eq_true,ite_true,ite_false,mem_Ico] <;>
        constructor <;> linarith [hz.1,hz.2]
    · rw [pullWord]
      change _ → pullAngle a b m (w 0) (pullWord a b m w' a) = a
      cases w 0 <;> simp only [digit,Bool.false_eq_true,ite_true,ite_false]
      · intro ht;rw [h₀ (by linarith)];simp [pullAngle]
      · intro ht;linarith [hz.1]

end LeanLibrary.ClosedWindowDigits
