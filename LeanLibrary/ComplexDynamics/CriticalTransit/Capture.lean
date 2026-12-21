module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Image

/-! Uniform capture of a marked critical iterate in the long strip. -/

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

variable {D₀ r₀ R₀ : ℝ} {j N : ℕ} {Y : ℂ → ℂ}

theorem fine_shift (q : Parameters D₀ r₀ R₀ ε ρ D R)
    (hh : h ∈ baseClass) (ha : a ∈ ball (0:ℂ) r₀) (hn : a ≠ 0) :
    ∀ w ∈ theta a D, ‖error (liftMap h a) w‖ ≤ 1/128 := by
  intro w hw
  have he := (q.setup.provides _ hh _ ha hn).uniform.2 w (theta_mono q.exclusion hw)
  linarith [q.setup.budget,q.setup.slope,q.setup.step,
    mul_le_mul_of_nonneg_right cost_ge q.setup.step.le]

theorem capture (p : Passage h a D R ρ W) (hn : 2*n ≤ N)
    (ht : (N:ℝ)+1+reserve R D ≤ a⁻¹.re) (hR : 128*(R+1) ≤ (n:ℝ))
    (he : ∀ w ∈ theta a D, ‖error (liftMap h a) w‖ ≤ 1/128)
    (ha : 0 < a.re) (hv : ‖x-(n:ℂ)‖ ≤ (n:ℝ)/64) :
    ∃ t ∈ ball (atIndex n) (n:ℝ), extended h a W N t = x := by
  have hp : 10 ≤ (n:ℝ) := by linarith [p.control.start.positive]
  have hc := atIndex_bound p hn (by linarith) hR he
  apply image_disk (p.long ht ha) hn hp p.shift
  rw [mem_ball,dist_eq_norm]
  have hu := norm_sub_le_norm_sub_add_norm_sub x (n:ℂ) (extended h a W N (atIndex n))
  rw [norm_sub_rev (n:ℂ)] at hu
  linarith

theorem marked (q : Parameters D₀ r₀ R₀ ε ρ D R) :
    ∃ j n : ℕ, 10 ≤ (n:ℝ) ∧ ∃ δ > 0, δ ≤ r₀ ∧ ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) δ,
      a ≠ 0 → |a.im| ≤ a.re → tracked h a (j+n) ∧ 2*n ≤ length a R D ∧
      ∀ N : ℕ, 2*n ≤ N → (N:ℝ)+1+reserve R D ≤ a⁻¹.re →
        ∃ t ∈ ball (atIndex n) (n:ℝ), projected h a (initial h a R) N t = orbit h a (j+n) := by
  obtain ⟨j,d,e⟩ := entry
  obtain ⟨n,hn⟩ := exists_nat_gt (max (128*exclusion d) (max (128*(R+1)) 10))
  obtain ⟨hd,hR,hp⟩ := (show 128*exclusion d < n ∧ 128*(R+1) < n ∧ (10:ℝ) < n from by
    simpa only [max_lt_iff] using hn)
  obtain ⟨s,hs,hh⟩ := e.reaches n hd.le
  obtain ⟨r,hr,hr',hu⟩ := q.uniform (2*n)
  refine ⟨j,n,hp.le,min r s,lt_min hr hs,(min_le_left _ _).trans hr',?_⟩
  intro f hf b hb hne hsector
  have hb' := ball_subset_ball (min_le_left _ _) hb
  obtain ⟨hl,p,_⟩ := hu f hf b hb' hne hsector
  obtain ⟨hc,v,_,hy,hv⟩ := hh _ hf _ (ball_subset_ball (min_le_right _ _) hb) hne
  have ha : 0 < b.re := by
    by_contra! hle
    exact hne (Complex.ext (by rw [zero_re]; linarith [abs_nonneg b.im])
      (by rw [zero_im]; exact abs_nonpos_iff.mp (hsector.trans hle)))
  refine ⟨hc,Nat.le_floor (by push_cast; exact hl),?_⟩
  intro N hN hT
  obtain ⟨t,ht,he⟩ := capture p hN hT hR.le (fine_shift q hf (ball_subset_ball hr' hb') hne) ha hv
  exact ⟨t,ht,by rwa [projected,comp_apply,he]⟩

end LeanLibrary.CriticalTransit
