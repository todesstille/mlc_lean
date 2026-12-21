module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Reach

/-! Cover large disks in lifted coordinates using a single iterate inside the chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftPassage LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPetal LeanLibrary.CriticalNeighborhood LeanLibrary.CriticalOrbit
open LeanLibrary.CriticalFatou LeanLibrary.AbelDistortion
variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

variable {X Y : ℂ → ℂ} {N : ℕ}

theorem Disk.cover_step (d : Disk f w R) (hr : 10 ≤ R)
    (he : ‖f (w+1) - (f w+1)‖ ≤ 1/4) : ball (f w) (R/8) ⊆ f '' ball w R := by
  refine d.cover ?_
  have hs : w+1 ∈ ball w R := by rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_one]; linarith
  have ht := (d.bounds hs).2
  rw [add_sub_cancel_left,norm_one,one_mul] at ht
  have hn := norm_sub_norm_le (1:ℂ) (f (w+1)-f w)
  rw [norm_one,norm_sub_rev (1:ℂ),sub_sub] at hn
  have hu : 1/R ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hr
  have hh : (9/10:ℝ)^2 ≤ (1-1/R)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  exact le_trans (by norm_num : (1/2:ℝ) ≤ 3/4*(9/10)^2)
    ((mul_le_mul (by linarith : 3/4 ≤ ‖f (w+1)-f w‖) hh (by norm_num) (norm_nonneg _)).trans ht)

def atIndex (n : ℕ) := AbelSeam.midpoint + n

theorem atIndex_re (n : ℕ) : (atIndex n).re = 1/2+n := by norm_num [atIndex,AbelSeam.midpoint]

theorem index_ball (hn : 2*n ≤ N) : ball (atIndex n) (n:ℝ) ⊆ wide N := by
  intro w hw
  have he := abs_lt.mp ((abs_re_le_norm (w-atIndex n)).trans_lt
    (by rwa [← dist_eq_norm] : ‖w-atIndex n‖ < (n:ℝ)))
  rw [sub_re,atIndex_re] at he
  have hi : 2*(n:ℝ) ≤ N := by exact_mod_cast hn
  constructor <;> linarith

theorem lifted_disk (hL : Long h a D N X Y) (hn : 2*n ≤ N) (hp : 10 ≤ (n:ℝ)) :
    Disk X (atIndex n) n := by
  refine ⟨by linarith,hL.lifted.mono (index_ball hn),?_⟩
  intro u hu v hv he
  exact hL.univalent (index_ball hn hu) (index_ball hn hv)
    (by rw [hL.projection,comp_apply,comp_apply,he])

theorem image_disk (hL : Long h a D N X Y) (hn : 2*n ≤ N) (hp : 10 ≤ (n:ℝ))
    (he : ∀ w ∈ theta a D, ‖error (liftMap h a) w‖ ≤ 1/4) :
    ball (X (atIndex n)) ((n:ℝ)/8) ⊆ X '' ball (atIndex n) n := by
  apply (lifted_disk hL hn hp).cover_step hp
  have hw := index_ball hn (mem_ball_self (x := atIndex n) (by linarith : (0:ℝ) < n))
  have hz : atIndex n + 1 ∈ wide N := index_ball hn (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_one]; linarith)
  rw [hL.shift _ hw hz]
  exact he _ (hL.range hw)

theorem low_drift {u : ℕ → ℂ} (c : Chain h a W z u n)
    (hs : ∀ i < n, ‖error (liftMap h a) (u i)‖ ≤ 1/128) :
    ‖u n-W z-(n:ℂ)‖ ≤ (n:ℝ)/128 := by
  have he (i : ℕ) (hi : i ∈ Finset.range n) : ‖u (i+1)-u i-1‖ ≤ 1/128 := by
    rw [Finset.mem_range] at hi
    rw [c.orbit i hi,sub_sub]
    exact hs i hi
  have hh := (norm_sum_le _ _).trans (Finset.sum_le_sum he)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,c.init,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  exact hh.trans (by linarith)

theorem atIndex_bound (p : Passage h a D R ρ W) (hn : 2*n ≤ N)
    (ht : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hR : 128*(R+1) ≤ (n:ℝ))
    (he : ∀ w ∈ theta a D, ‖error (liftMap h a) w‖ ≤ 1/128) :
    ‖extended h a W N (atIndex n) - (n:ℂ)‖ ≤ (n:ℝ)/64 := by
  have hi : n ≤ N := by omega
  have hm : AbelSeam.midpoint ∈ slice := by norm_num [slice,AbelSeam.midpoint]
  have hx := slice_strip hm
  have hu := limit_index ht hi
  have hd := low_drift (p.chain hx hu).1
    (fun i hlt => he _ (p.inside hx (limit_index hu hlt.le)))
  have hb : ‖W AbelSeam.midpoint‖ ≤ R+1 := by
    rw [p.control.start.chart.normalized]
    exact (norm_add_le _ _).trans (by
      rw [norm_midpoint,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [p.control.start.positive])]
      linarith)
  rw [p.patch hi (by rwa [atIndex,add_sub_cancel_right]),atIndex,add_sub_cancel_right]
  have hv := norm_sub_norm_le (path h a W AbelSeam.midpoint n - n) (W AbelSeam.midpoint)
  rw [sub_right_comm] at hv
  linarith

end LeanLibrary.CriticalTransit
