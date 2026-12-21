module

public import LeanLibrary.ComplexDynamics.ClosedWindowDigits.Result

/-! Stabilization of rescaled lifts and compact control of all suffix profiles. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RescaledWindows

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

open LeanLibrary.ClosedWindowDigits

/-- Left endpoint of the corresponding binary interval. -/
def start : {n : ℕ} → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n+1, w => (start (fun j : Fin n => w j.succ) + digit (w 0))/2

/-- Subtract all full turns before expanding the normalized lift. -/
def profile (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) (p : ℤ)
    {n : ℕ} (w : Fin n → Bool) (s t : ℝ) :=
  (2:ℂ)^n*(value L a b m w s t - (p + start w : ℝ)*I)

theorem start_cons (w : Fin n → Bool) (i : Bool) :
    start (n:=n+1) (Fin.cons i w) = (start w + digit i)/2 := by
  simp only [start,Fin.cons_zero,Fin.cons_succ]

theorem profile_cont (hl : ChordLog E L) (a b : ℝ) (m : ℕ) (p : ℤ)
    (w : Fin n → Bool) (B : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => profile L a b m p w z.1 z.2) (Icc a b ×ˢ Ioc 0 B) :=
  continuousOn_const.mul ((value_cont hl a b m w B).sub continuousOn_const)

theorem positive (hd : DirectDisk E) (hl : ChordLog E L) (hz : 0 < z.re) :
    0 < (lifted L z).re := by
  have hh : ‖wire (lifted L z)‖ < 1 := by
    rw [lifted_eq hl hd hz]
    exact mem_ball_zero_iff.mp (hd.maps (wire_mem hz).1)
  rw [wire,norm_exp,Real.exp_lt_one_iff,mul_re,neg_re,neg_im] at hh
  norm_num at hh
  exact pos_of_mul_pos_right (by linarith : 0 < Real.pi * (lifted L z).re) Real.pi_pos.le

theorem profile_pos (hd : DirectDisk E) (hl : ChordLog E L) (a b : ℝ) (m : ℕ)
    (p : ℤ) (w : Fin n → Bool) (s : ℝ) (ht : 0 < t) :
    0 < (profile L a b m p w s t).re := by
  have hp := mul_pos (pow_pos (shoulder_pos (m+1)) n) ht
  have he : 0 < (value L a b m w s t).re :=
    positive hd hl (by rw [loc_re];exact hp :
      0 < (loc (shoulderLevel (m+1)^n*t) (pullWord a b m w s)).re)
  rw [profile,← ofReal_ofNat (n:=2),← ofReal_pow]
  simp only [mul_re,ofReal_re,ofReal_im,sub_re,I_re,zero_mul,mul_zero,sub_zero]
  exact mul_pos (by positivity : 0 < (2:ℝ)^n) he

theorem stable (h : Data c e a b m x y r U D V H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) p)
    (hB : 0 < B) :
    ∀ᶠ n in atTop, ∀ w : Fin n → Bool, ∀ i : Bool, ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B,
      profile L a b m p (n:=n+1) (Fin.cons i w) s t = profile L a b m p w s t := by
  filter_upwards [ClosedWindowDigits.uniform h hl hb hB] with n hn
  intro w i s hs t ht
  have he := hn w i s hs t ht
  rw [profile,profile,pow_succ,start_cons]
  push_cast at he ⊢
  linear_combination (2:ℂ)^n*he

end LeanLibrary.RescaledWindows
