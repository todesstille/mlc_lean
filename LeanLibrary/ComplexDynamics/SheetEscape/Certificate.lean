module

public import LeanLibrary.ComplexDynamics.SheetEscape.Quadratic

/-! Escape certificates compose, even for different base maps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetEscape

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem drift (hg : Branch f S g) (hu : u ∈ X) (hh : 266 ≤ ‖project u‖) :
    ‖project u - project (g u) - 10‖ ≤ 5 := by
  rcases hg.chosen with ⟨_,rfl⟩|⟨φ,hφ,rfl⟩
  · exact quad_drift hu hh
  · exact cubic_drift hφ.normal hu hh

theorem advance (hg : Branch f S g) (hu : u ∈ X) (hh : 266 ≤ ‖project u‖) :
    (project (g u)).re ≤ (project u).re - 5 := by
  have he := abs_re_le_norm (project u - project (g u) - 10)
  have hl := (abs_le.mp (he.trans (drift hg hu hh))).1
  rw [sub_re,sub_re,re_ofNat] at hl
  linarith

theorem far_left (hz : z.re ≤ -266) : 266 ≤ ‖z‖ := by
  linarith [(abs_le.mp (abs_re_le_norm z)).1]

structure Escape (n : ℕ) (g : ℂ → ℂ) : Prop where
  maps : MapsTo g X X
  analytic : AnalyticOnNhd ℂ g X
  shift : ∀ u ∈ X, (project u).re ≤ -266 →
    (project (g u)).re ≤ (project u).re - 5*n

variable {m n : ℕ}

theorem identity : Escape 0 id :=
  ⟨mapsTo_id _,fun _ _ => analyticAt_id,fun _ _ _ => by simp⟩

theorem single (hg : Branch f S g) : Escape 1 g :=
  ⟨hg.maps,hg.analytic,fun _ hu hh => by simpa using advance hg hu (far_left hh)⟩

theorem Escape.join (hh : Escape m f) (hg : Escape n g) : Escape (m+n) (g ∘ f) := by
  refine ⟨hg.maps.comp hh.maps,hg.analytic.comp hh.analytic hh.maps,?_⟩
  intro u hu h
  have hc := hh.shift u hu h
  have hd := hg.shift _ (hh.maps hu) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [comp_apply,Nat.cast_add];linarith

theorem iterates (hg : Branch f S g) (n : ℕ) : Escape n (g^[n]) := by
  induction n with
  | zero => exact identity
  | succ n ih =>
    rw [iterate_succ']
    exact ih.join (single hg)

theorem Escape.estimate (hg : Escape n g) (hu : u ∈ X) (hh : (project u).re ≤ -266) :
    ‖g u‖^2 * (266 + 5*n) ≤ 4 := by
  have hs := hg.shift _ hu hh
  have hl : 266 + 5*n ≤ ‖project (g u)‖ := by
    linarith [(abs_le.mp (abs_re_le_norm (project (g u)))).1]
  rw [project_norm,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hg.maps hu).1)),mul_comm] at hl
  exact hl

end LeanLibrary.SheetEscape
