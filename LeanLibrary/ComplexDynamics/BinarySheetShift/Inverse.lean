module

public import LeanLibrary.ComplexDynamics.BinarySheetShift.Forward

/-! BinarySheetShift — Inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BinarySheetShift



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
open LeanLibrary.RayScalingEnds
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

open LeanLibrary.DelayedRayTargets
variable {d : Family c p M V G}
local notation "H₊" => OrderedExteriorLift.half

open LeanLibrary.HalfPlaneSheets
open LeanLibrary.BinaryRayOrder
variable {e f : Family c p M V G} {b b' : Bool}

theorem residue {m n p : ℕ} (hm : m < p) (hn : n < p) (he : (m+1)%p=(n+1)%p) :
    m = n := by
  rcases eq_or_lt_of_le (show m+1 ≤ p from hm) with hm|hm
  · subst p
    rw [Nat.mod_self] at he
    rcases eq_or_lt_of_le (show n+1 ≤ m+1 from hn) with hn|hn
    · omega
    · rw [Nat.mod_eq_of_lt hn] at he
      omega
  rw [Nat.mod_eq_of_lt hm] at he
  rcases eq_or_lt_of_le (show n+1 ≤ p from hn) with hn|hn
  · subst p
    rw [Nat.mod_self] at he
    omega
  rw [Nat.mod_eq_of_lt hn] at he
  omega

theorem Link.left {A : Atlas c p M V G} {j : ℤ}
    (h : Link A e b d i) (h' : Link A f b' d j) :
    e = f ∧ b = b' ∧ i = j := by
  have ht := residue e.property.1 f.property.1 (h.time.symm.trans h'.time)
  have hx := in_slit in_polygon
  have he : A.map e (halve b anchor) + ((i-j:ℤ):ℂ)*vertical = A.map f (halve b' anchor) := by
    have hh := (h.eq _ hx.1).symm.trans (h'.eq _ hx.1)
    rw [ht] at hh
    rw [Int.cast_sub]
    linear_combination hh
  have hy := (turns (i-j)).mpr ((A.full e).sheet.hit _ (halve_pos hx.1 b))
  rw [he,ht] at hy
  obtain ⟨_,hl,hr⟩ := (hy.and ((A.full f).sheet.hit _ (halve_pos hx.1 b'))).exists
  have hb := distinct A.chart hx (hl.symm.trans hr)
  subst b'
  obtain ⟨hd,hij⟩ := A.same (halve_slit hx b) ht he
  exact ⟨hd,rfl,sub_eq_zero.mp hij⟩

theorem prev_time (hp : 0 < p) (hm : m < p) (hn : n+1=m+p) :
    (n%p+1)%p = m ∧ n/p + (n%p+1)/p = 1 := by
  constructor
  · rw [Nat.mod_add_mod,hn,Nat.add_mod_right,Nat.mod_eq_of_lt hm]
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.mul_add,Nat.mul_one]
  have ha := Nat.mod_add_div n p
  have hb := Nat.mod_add_div (n%p+1) p
  rw [Nat.mod_add_mod,hn,Nat.add_mod_right,Nat.mod_eq_of_lt hm] at hb
  omega

variable (A : Atlas c p M V G)

theorem prev_exists (d : Family c p M V G) : ∃ e b i, Link A e b d i := by
  have hx := in_slit in_polygon
  let n := d.val.1+1*p-1
  have hp := A.positive
  obtain ⟨r,hr⟩ := earlier A.chart hx.1 (l:=1) (k:=1) (by omega)
    A.linear rfl ((A.full d).sheet.hit _ hx.1)
  have hf := DelayedRayTargets.forward A.chart hx.1 1 r
  rw [iterate_one] at hf
  obtain ⟨b,hb⟩ := half_choice A.chart hx.1 hf
  rw [hb] at hr
  obtain ⟨e,j,ht,he⟩ := A.normalize (halve_slit hx b) (Nat.mod_lt _ hp) (reduce hr)
  obtain ⟨d',i,hl⟩ := link A e b
  obtain ⟨ht',hs⟩ := prev_time (n:=n) hp d.property.1 (by unfold n;omega)
  have hd : d'.val.1 = d.val.1 := by rw [hl.time,ht];exact ht'
  have hw : A.map d anchor + ((j+i:ℤ):ℂ)*vertical = A.map d' anchor := by
    rw [hl.eq _ hx.1,he,ht,Int.cast_add,Nat.cast_one]
    have hq := congrArg (fun t : ℕ => (t:ℂ)) hs
    simp only [Nat.cast_add,Nat.cast_one] at hq
    unfold n at hq
    linear_combination -M * hq
  have ha := (A.same hx hd.symm hw).1
  subst d'
  exact ⟨e,b,i,hl⟩

end LeanLibrary.BinarySheetShift
