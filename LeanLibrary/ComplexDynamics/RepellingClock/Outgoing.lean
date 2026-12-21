module

public import LeanLibrary.ComplexDynamics.RepellingClock.Clock

/-! RepellingClock — Outgoing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingClock

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess

variable (B : Clock)

/-- Positive orientation for the forward map. -/
def Clock.out (z : ℂ) := -B.Φ (B.P.a / z)

theorem Clock.out_analytic : AnalyticOnNhd ℂ B.out (B.P.lobe B.R) := by
  intro z hz
  have ha : AnalyticAt ℂ (fun w => B.P.a/w) z :=
    analyticAt_const.fun_div analyticAt_id (B.P.punctured B.deep hz)
  have hc : B.P.a/z ∈ rightOf B.R := hz
  exact ((B.abel.analyticOnNhd _ hc).comp ha).neg

theorem Clock.out_inj : InjOn B.out (B.P.lobe B.R) := by
  intro z hz w hw h
  have he : B.P.a/z = B.P.a/w :=
    B.abel.injOn (show B.P.a/z ∈ rightOf B.R from hz) hw (neg_injective h)
  rw [← inv_inv B.P z,he,inv_inv]

theorem Clock.out_step (hz : z ∈ B.P.lobe B.R) :
    B.out (B.P.f z) = B.out z - 1 := by
  have hh := B.abel.iterate_apply (show B.P.a/z ∈ rightOf B.R from hz) 1
  rw [iterate_one,step,inv_inv,Nat.cast_one] at hh
  rw [Clock.out,Clock.out,hh]
  ring

theorem Clock.out_image (hr : 0 < r) (hz : z ∈ B.P.lobe (B.R + 2*r)) :
    ball (B.out z) r ⊆ B.out '' (B.P.lobe B.R) := by
  intro y hy
  have hh : -y ∈ ball (B.Φ (B.P.a / z)) r := by
    rw [mem_ball,← dist_neg_neg,neg_neg]
    exact hy
  obtain ⟨W,hW,he⟩ := B.margin hr (z := B.P.a/z) hz hh
  exact ⟨B.P.a/W,in_lobe _ hW,by rw [Clock.out,inv_inv,he,neg_neg]⟩

end LeanLibrary.RepellingClock
