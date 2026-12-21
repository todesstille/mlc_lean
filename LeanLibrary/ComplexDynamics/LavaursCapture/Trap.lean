module

public import LeanLibrary.ComplexDynamics.LavaursCapture.Moving

/-! LavaursCapture — Trap. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursCapture

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

open LeanLibrary.JointTransit

theorem captured (hc : IsCompact K) (hk : 0 < k)
    (hi : MapsTo ((quadraticMap c)^[k]) K K)
    (ha : (quadraticMap c)^[j] 0 ∈ K) : c ∈ mandelbrotSet := by
  obtain ⟨C,hC⟩ := hc.bddAbove_image (continuous_potential c).continuousOn
  rw [mem_mandelbrotSet_iff]
  apply (filled_iter_iff c 0 j).mp
  have hp : 0 ≤ potential c ((quadraticMap c)^[j] 0) := Polynomial.dynamicalGreen_nonneg (by simp) _
  refine potential_zero.mp (le_antisymm (le_of_not_gt fun hh => ?_) hp)
  have he := (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hk.ne')).atTop_mul_const hh
  obtain ⟨m,hm⟩ := (he.eventually (eventually_gt_atTop C)).exists
  have hb := hC (mem_image_of_mem _ ((hi.iterate m) ha))
  rw [heights_return (fun x => quadratic_height c x k)] at hb
  exact hm.not_ge hb

def trap (t : ℂ) (K : Set ℂ) (k j : ℕ) :=
  IsCompact K ∧ 0 < k ∧ (∀ w ∈ K, ready t k w) ∧ MapsTo ((lavaurs t)^[k]) K (interior K) ∧
    ready t j 0 ∧ (lavaurs t)^[j] 0 ∈ interior K

/-- A compact trap for any fixed iterate of a Lavaurs map controls
a full phase neighborhood, even if the critical orbit enters it late. -/
theorem neighborhood (h : trap t K k j) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 t, plane p.1 p.2 ∈ mandelbrotSet := by
  obtain ⟨hc,hk,hr,hi,hj,he⟩ := h
  have h₁ : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 t, MapsTo (late p k) K K :=
    compact_eventually (P := fun p w => late p k w ∈ K) hc
      (fun w hw => (returns (hr w hw)).eventually (mem_interior_iff_mem_nhds.mp (hi hw)))
  have h₂ := (enter hj).eventually (mem_interior_iff_mem_nhds.mp he)
  filter_upwards [h₁,h₂] with p ha hb
  refine captured (j := (p.1+1)*j) hc (Nat.mul_pos (Nat.succ_pos p.1) hk) ?_ ?_
  · rw [iterate_mul]
    exact ha
  rw [iterate_mul]
  exact hb

theorem uniform_trap (h : trap t K k j) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, MapsTo (plane n) (ball t r) mandelbrotSet := by
  obtain ⟨_,hA,B,hB,hH⟩ := eventually_prod_iff.mp (neighborhood h)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hB
  exact ⟨r,hr,hA.mono fun _ ha _ hw => hH ha (hb hw)⟩

end LeanLibrary.LavaursCapture
