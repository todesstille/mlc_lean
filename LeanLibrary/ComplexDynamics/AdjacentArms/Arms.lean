module

public import LeanLibrary.ComplexDynamics.AdjacentArms.Chart

/-! AdjacentArms — Arms. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentArms

open Complex Function Set Filter Metric Topology

open LeanLibrary.LiftedFamily LeanLibrary.OuterBridge LeanLibrary.PrimaryRotationSize
open LeanLibrary.PrimaryCubicUpper LeanLibrary.MeridianArc LeanLibrary.AdjacentCuts
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.CardioidPortrait
open LeanLibrary.HyperbolicComponents LeanLibrary.BottomCut LeanLibrary.TraceBarrier
open LeanLibrary.PeriodicDirections LeanLibrary.UnitFractionOrbit LeanLibrary.CriticalShot
variable {B R : ℝ} {n p m : ℕ} {x y a c : ℂ} {V : Set ℂ}

variable {α β : ℝ}

theorem apart (hp : 1 < p) (hw : WakeData α β m c) (hc : c ∈ closure mainCardioid)
    (he : c ≠ plane p 0) : Disjoint (limb p) (closedWake α β c) := by
  have hd := TruncatedWake.primary hp
  have hh := NestedWakes.wakes_separate hw hd he
    (wake_misses_cardioid hw (upper_cardioid (by simp))) (wake_misses_cardioid hd hc)
  exact Set.disjoint_left.mpr (fun _ hz hz' => Set.disjoint_left.mp hh hz'.2 hz.2)

theorem member (hh : Hit m n x) (hx : plane m x ∈ mandelbrotSet) :
    plane m x ∈ limb (n+2) := by
  rw [limb,vertex]
  exact ⟨hx,subset_closure hh.side⟩

theorem ends_eq (n : ℕ) :
    plane (n+3) (-1) = plane (n+4) 0 ∧ plane (n+3) 1 = plane (n+2) 0 := by
  simp only [plane,angle,Nat.cast_add,Nat.cast_ofNat,sub_zero]
  rw [show (n:ℂ)+3- -1 = n+4 by ring,show (n:ℂ)+3-1 = n+2 by ring]
  exact ⟨rfl,rfl⟩

theorem barriers :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∀ {α β m c}, WakeData α β m c →
    c ∈ closure mainCardioid → c ≠ plane (n+4) 0 → c ≠ plane (n+2) 0 →
    ∀ a : ℂ, a.im = 0 → |a.re| < 1 →
    ∃ S : Set ℂ, Barrier S a (-1) 1 ∧ S ⊆ closedBall 0 B ∧
      ∀ z ∈ S, z.im < 0 → plane (n+3) z ∉ closedWake α β c := by
  obtain ⟨R,hR,hr⟩ := AdjacentCuts.pair
  obtain ⟨B,hB,hb⟩ := chart R
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  refine ⟨max R B,lt_max_of_lt_left hR,?_⟩
  filter_upwards [hr,eventually_ge_atTop N] with n hn hn'
  obtain ⟨x,y,V,h⟩ := hn
  have hg := hN (n+3) (by omega)
  obtain ⟨L,hk,hl,hi,hx,hL⟩ := hg (n+4) (by omega) (by omega) (-1) (by simp) (ends_eq n).1
  obtain ⟨U,hk',hu,hj,hy,hU⟩ := hg (n+2) (by omega) (by omega) 1 (by simp) (ends_eq n).2
  have hx' : x ∈ L := hx x (h.bounded x h.first).1
    (member h.left (show x ∈ V ∩ plane (n+3) ⁻¹' mandelbrotSet by rw [h.contact];simp).2)
  have hy' : y ∈ U := hy y (h.bounded y h.last).1
    (member h.right (show y ∈ V ∩ plane (n+3) ⁻¹' mandelbrotSet by rw [h.contact];simp).2)
  intro α β m c hw hc he hf a ha ha'
  have hv := h.away hw hc (by rwa [← vertex]) (by rwa [← vertex])
  refine h.complete ha ha' hv hk hk' hl hu hx' hy' hi hj ?_ ?_
  · intro z hz
    obtain ⟨hb,hz'⟩ := hL z hz
    exact ⟨hb,hz'.imp_right fun hh => ⟨hh.1,Set.disjoint_left.mp
      (apart (by omega) hw hc he) hh.2⟩⟩
  · intro z hz
    obtain ⟨hb,hz'⟩ := hU z hz
    exact ⟨hb,hz'.imp_right fun hh => ⟨hh.1,Set.disjoint_left.mp
      (apart (by omega) hw hc hf) hh.2⟩⟩

end LeanLibrary.AdjacentArms
