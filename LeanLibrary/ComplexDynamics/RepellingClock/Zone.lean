module

public import LeanLibrary.ComplexDynamics.RepellingClock.Translate

/-! RepellingClock — Zone. -/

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

open LeanLibrary.PeriodicAnchor LeanLibrary.FirstAccess
open LeanLibrary.CanonicalRayCharts LeanLibrary.MarkedProjection LeanLibrary.AccessSide
local notation "J" => unitInterval
variable {m : ℕ}

variable (B : Clock) {A s : ℝ}

def Clock.zone (n : ℕ) (s A : ℝ) :=
  basin ∩ mark ⁻¹' (B.P.lobe s ∩ B.out ⁻¹' ball (-(n:ℂ)) A)

theorem Clock.zone_open (n : ℕ) (hs : B.R ≤ s) (A : ℝ) : IsOpen (B.zone n s A) := by
  have hh : B.P.lobe s ⊆ B.P.lobe B.R :=
    fun z hz => lt_of_le_of_lt hs (show s < (B.P.a/z).re from hz)
  exact analytic_mark.continuousOn.isOpen_inter_preimage basin_open
    ((B.out_analytic.continuousOn.mono hh).isOpen_inter_preimage
      (B.P.open_lobe (B.deep.trans hs)) isOpen_ball)

theorem Clock.zone_limit (m : ℕ) : ∃ A > (0:ℝ), ∀ s : ℝ, ∀ᶠ n in atTop,
    ∀ a b, 0 < a → pairSet (row (2^m) (n+1)) (row (2^m) (n+2)) a b ⊆ B.zone n s A := by
  obtain ⟨L,hL,h⟩ := B.offset_bound m
  refine ⟨L+1,by positivity,fun s => ?_⟩
  have hp : (2:ℤ)^m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hu := full_arcs m B.P s
  filter_upwards [hu,h,(tendsto_add_atTop_nat 1).eventually hu,
      (tendsto_add_atTop_nat 1).eventually h] with n hn hh hn' hh' a b ha z hz
  rcases PhysicalSeams.in_links hp n ha b hz with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · refine ⟨link_interior hp _ _,hn u,?_⟩
    rw [Set.mem_preimage,mem_ball,dist_eq_norm,sub_neg_eq_add]
    exact (hh u).trans (lt_add_one _)
  · refine ⟨link_interior hp _ _,hn' u,?_⟩
    rw [Set.mem_preimage,mem_ball,dist_eq_norm,sub_neg_eq_add]
    have hl := hh' u
    rw [Nat.cast_succ,← add_assoc] at hl
    have hm := norm_sub_le (B.out (imageLink (2^m) (n+1) u) + (n:ℂ) + 1) 1
    rw [add_sub_cancel_right,norm_one] at hm
    exact hm.trans_lt (by linarith)

end LeanLibrary.RepellingClock
