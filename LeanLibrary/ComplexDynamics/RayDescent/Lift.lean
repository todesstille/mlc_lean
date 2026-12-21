module

public import LeanLibrary.ComplexDynamics.RayDescent.Chain

/-! RayDescent — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayDescent

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

theorem Chain.identify (H : Chain c q n S x y G) (hu : periodicDirection q u)
    (hr : 0 < r) (ha : potential c (G n x) = (2^q:ℝ)^n*r)
    (ht : ∀ t ∈ S, potential c (G n x) ≤ potential c (G n t))
    (hm : ∀ t ∈ S, marked c u (G n t)) :
    parameterRay u r = c ∧
    ∀ i < n, ∀ t ∈ S, (quadraticMap c)^[q] (G i t) = G (i+1) t := by
  have hd := H.descent hu (ha.symm ▸ (show 0 < (2^q:ℝ)^n*r by positivity)) ht hm
  constructor
  · have hb := hd 0 (Nat.zero_le n) x H.left
    rw [H.start] at hb
    rw [H.heights le_rfl H.left] at ha
    have hc : potential c c = r := mul_left_cancel₀ (by positivity) ha
    rw [← hc]
    exact upper_identifies_parameter hu.1 hb.1 hb.2
  intro i hi t h
  have he := (advance hu (hd i hi.le t h)).2
  rw [height_eq (H.step i hi t h),(hd (i+1) hi t h).2] at he
  exact he.symm

def pieces (γ : ℝ → ℂ) (i : ℕ) (s : ℝ) : ℂ := γ (i+s)

theorem chain_of_path
    (hc : ContinuousOn γ (Icc 0 (n+1:ℝ))) (h0 : γ 0 = c)
    (he : ∀ s ∈ Icc (0:ℝ) n, meet c ((quadraticMap c)^[q] (γ s)) (γ (s+1))) :
    Chain c q n (Icc (0:ℝ) 1) 0 1 (pieces γ) where
  connected := isPreconnected_Icc
  left := left_mem_Icc.mpr zero_le_one
  right := right_mem_Icc.mpr zero_le_one
  continuous i hi := by
    refine hc.comp (f := fun t => (i:ℝ)+t) (by fun_prop) ?_
    intro t ht
    exact ⟨add_nonneg (by positivity) ht.1,add_le_add (by exact_mod_cast hi) ht.2⟩
  contact i _ := by simp [pieces]
  step i hi t ht := by
    have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    have hv : (i:ℝ)+t ∈ Icc (0:ℝ) n :=
      ⟨add_nonneg (by positivity) ht.1,by linarith [ht.2]⟩
    simpa [pieces,add_right_comm] using he _ hv
  start := by simpa [pieces] using h0

/-- Only the last unit interval needs a marked ray. Earlier portions
need the orbit relation after some extra iterates, point by point. -/
theorem ray_from_tail (hu : periodicDirection q u) (hr : 0 < r)
    (hc : ContinuousOn γ (Icc 0 (n+1:ℝ))) (h0 : γ 0 = c)
    (he : ∀ s ∈ Icc (0:ℝ) n, meet c ((quadraticMap c)^[q] (γ s)) (γ (s+1)))
    (ha : potential c (γ n) = (2^q:ℝ)^n*r)
    (ht : ∀ s ∈ Icc (n:ℝ) (n+1), potential c (γ n) ≤ potential c (γ s) ∧
      marked c u (γ s)) :
    parameterRay u r = c := by
  have h := chain_of_path hc h0 he
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    ht (n+s) ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩
  exact (h.identify hu hr (by simpa [pieces] using ha)
    (fun s hs => by simpa [pieces] using (hb s hs).1) (fun s hs => (hb s hs).2)).1

end LeanLibrary.RayDescent
