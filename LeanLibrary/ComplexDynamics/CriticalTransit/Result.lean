module

public import LeanLibrary.ComplexDynamics.CriticalTransit.Marking

/-! Uniform finite marking of the unnormalized long strip. -/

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

/-- Translating the chart so that this iterate has coordinate J+1
leaves a bounded interval to recover on the left. -/
structure Mark (h : ℂ → ℂ) (a : ℂ) (Y : ℂ → ℂ) (N J : ℕ) (t : ℂ) : Prop where
  tracking : tracked h a J
  inside : t ∈ wide N
  value : Y t = orbit h a J
  left : t.re + 1/32 ≤ (J:ℝ)
  bounded : ‖t‖ ≤ 2*(J:ℝ)+1
  unique : ∀ w ∈ wide N, Y w = orbit h a J → w = t

theorem mark_uniform (q : Parameters D₀ r₀ R₀ ε ρ D R) :
    ∃ J : ℕ, ∃ δ > 0, δ ≤ r₀ ∧ ∀ h ∈ baseClass, ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
      2*J ≤ length a R D ∧ Passage h a D R ρ (initial h a R) ∧
      ∀ N : ℕ, 2*J ≤ N → (N:ℝ)+1+reserve R D ≤ a⁻¹.re →
        Long h a D N (extended h a (initial h a R) N) (projected h a (initial h a R) N) ∧
        MapsTo (projected h a (initial h a R) N) (wide N) localDisk ∧
        ∃ t, Mark h a (projected h a (initial h a R) N) N J t := by
  obtain ⟨j,n,_,s,hs,_,hc⟩ := marked q
  obtain ⟨r,hr,ht,hu⟩ := q.uniform (2*((j:ℝ)+n))
  refine ⟨j+n,min r s,lt_min hr hs,(min_le_left _ _).trans ht,?_⟩
  intro f hf b hb hne hsector
  obtain ⟨hp,_,hm⟩ := hc f hf b (ball_subset_ball (min_le_right _ _) hb) hne hsector
  obtain ⟨hl,p,hg⟩ := hu f hf b (ball_subset_ball (min_le_left _ _) hb) hne hsector
  refine ⟨Nat.le_floor (by push_cast; exact hl),p,?_⟩
  intro N hN hT
  obtain ⟨hL,hd⟩ := hg N hT
  have hn : 2*n ≤ N := by omega
  obtain ⟨t,ht,he⟩ := hm N hn hT
  have hx := index_ball hn ht
  refine ⟨hL,hd,t,hp,hx,he,marked_left hL p.control.input hd hp hx he,?_,
    fun _ hw hy => hL.univalent hw hx (hy.trans he.symm)⟩
  rw [mem_ball,dist_eq_norm] at ht
  have hv := norm_add_le AbelSeam.midpoint (n:ℂ)
  rw [norm_midpoint,norm_natCast] at hv
  unfold atIndex at ht
  push_cast
  linarith [norm_sub_norm_le t (AbelSeam.midpoint+n),Nat.cast_nonneg (α := ℝ) j]

end LeanLibrary.CriticalTransit
