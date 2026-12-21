module

public import LeanLibrary.ComplexDynamics.RepellingFatou.Induced

/-! Uniform entry into a local repelling petal with an arbitrary prescribed depth. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingFatou

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

variable {K : Set ℂ}

theorem time_norm (hf : f ∈ baseClass) (u : ℂ) : 4*‖time f u‖ ≤ ‖project u‖ := by
  rw [scale_project hf,norm_mul,norm_mul,norm_neg,norm_ofNat]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
    (show 1 ≤ ‖coeff f‖ from (coefficient_bounds hf).1)) (by norm_num)

theorem linear_time (hk : IsCompact K) (hi : K ⊆ X) :
    ∃ B : ℝ, ∀ {f S g}, Branch f S g → ∀ u ∈ K, ∀ n : ℕ,
      n/2 - B ≤ (time f (g^[n] u)).re := by
  obtain ⟨C,hC,h⟩ := linear_escape hk hi
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+8000000)/5)
  refine ⟨(C + 17*N)/4,?_⟩
  intro f S g hg u hu n
  have he (m : ℕ) (hm : m ≤ N) : m/2 - (C + 17*N)/4 ≤ (time f (g^[m] u)).re := by
    have hc : (m:ℝ) ≤ N := by exact_mod_cast hm
    linarith [(abs_le.mp (abs_re_le_norm (time f (g^[m] u)))).1,
      time_norm hg.based.base (g^[m] u),(h hg _ hu m).2]
  induction n with
  | zero => exact he _ (Nat.zero_le _)
  | succ n ih =>
    rcases lt_or_ge n N with hl|hl
    · exact he _ (Nat.succ_le_of_lt hl)
    have hnr : (N:ℝ) ≤ n := by exact_mod_cast hl
    have hp : 8000000 ≤ ‖project (g^[n] u)‖ := by
      linarith [(abs_le.mp (abs_re_le_norm (project (g^[n] u)))).1,(h hg _ hu n).1]
    have hs := time_advance hg (hg.maps.iterate n (hi hu)) hp
    rw [iterate_succ_apply',Nat.cast_succ];linarith

def petal (f : ℂ → ℂ) (R : ℝ) := X ∩ (time f ⁻¹' plane R)

theorem entry (hk : IsCompact K) (hi : K ⊆ X) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {f S g}, Branch f S g → MapsTo (g^[n]) K (petal f R) := by
  obtain ⟨B,hB⟩ := linear_time hk hi
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(R+B))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro f S g hg u hu
  refine ⟨hg.maps.iterate n (hi hu),?_⟩
  change R < (time f (g^[n] u)).re
  have hc : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith [hB hg u hu n]

end LeanLibrary.RepellingFatou
