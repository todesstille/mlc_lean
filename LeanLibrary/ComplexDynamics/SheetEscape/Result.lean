module

public import LeanLibrary.ComplexDynamics.SheetEscape.Montel

/-! A uniform escape time and a common linear drift on compact subsets. -/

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

theorem outgoing (hg : Branch f S g) (hu : u ∈ X) (hh : 34 ≤ ‖project (g u)‖) :
    ‖project u - project (g u) - 10‖ ≤ 5 := by
  rcases hg.chosen with ⟨_,rfl⟩|⟨φ,hφ,rfl⟩
  · exact quad_estimate hu hh
  have he := large_projection hφ.normal hu (by linarith : 20 ≤ ‖project (step φ u)‖)
  exact cubic_estimate hφ.normal hu (by linarith [norm_le_norm_sub_add (project (step φ u)) (exterior u)])

theorem step_bound (hg : Branch f S g) (hu : u ∈ X) (hh : 34 ≤ ‖project (g u)‖) :
    (project (g u)).re ≤ (project u).re - 5 ∧ ‖project (g u)‖ ≤ ‖project u‖ + 15 := by
  have he := outgoing hg hu hh
  have hl := (abs_le.mp ((abs_re_le_norm _).trans he)).1
  rw [sub_re,sub_re,re_ofNat] at hl
  refine ⟨by linarith,?_⟩
  have hs := norm_le_norm_sub_add (project u - project (g u)) 10
  rw [norm_ofNat] at hs
  have hd := norm_sub_norm_le (project (g u)) (project u)
  rw [norm_sub_rev] at hd
  linarith

theorem upper (hg : Branch f S g) (hu : u ∈ X) (n : ℕ) :
    (project (g^[n] u)).re ≤ max 34 (project u).re ∧
    ‖project (g^[n] u)‖ ≤ max 34 ‖project u‖ + 15*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ]
    rcases lt_or_ge ‖project (g (g^[n] u))‖ 34 with h|h
    · exact ⟨((Complex.re_le_norm _).trans h.le).trans (le_max_left _ _),
        by linarith [le_max_left (34:ℝ) ‖project u‖,Nat.cast_nonneg (α := ℝ) n]⟩
    obtain ⟨hr,hs⟩ := step_bound hg (hg.maps.iterate n hu) h
    exact ⟨by linarith [ih.1],by linarith [ih.2]⟩

variable {K : Set ℂ}

theorem eventually_deep (hk : IsCompact K) (hi : K ⊆ X) :
    ∀ᶠ n : ℕ in atTop, ∀ {f S g}, Branch f S g → ∀ u ∈ K,
      266 ≤ ‖project (g^[n] u)‖ := by
  filter_upwards [uniform_escape hk hi (by norm_num : (0:ℝ) < 1/10)] with n hn
  intro f S g hg u hu
  have hs := hn _ (iterates hg n) _ hu
  have hh := (hg.maps.iterate n (hi hu)).1
  rw [project_norm,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hh))]
  nlinarith [norm_nonneg (g^[n] u)]

/-- The same additive constant works for all initial points on the compact
and all quadratic and cubic base maps, including the initial transient. -/
theorem linear_escape (hk : IsCompact K) (hi : K ⊆ X) :
    ∃ C : ℝ, 34 ≤ C ∧ ∀ {f S g}, Branch f S g → ∀ u ∈ K, ∀ n : ℕ,
      (project (g^[n] u)).re ≤ C - 5*n ∧ ‖project (g^[n] u)‖ ≤ C + 15*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_deep hk hi)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f := project)
    (fun z hz => (project_analytic (hi hz).1).continuousAt.continuousWithinAt)
  refine ⟨max 34 B + 5*N,by linarith [le_max_left (34:ℝ) B,Nat.cast_nonneg (α := ℝ) N],?_⟩
  intro f S g hg u hu n
  have hh := max_le_max_left (34:ℝ) (hB _ hu)
  have hr := max_le_max_left (34:ℝ) ((Complex.re_le_norm _).trans (hB _ hu))
  constructor
  · induction n with
    | zero =>
      have h := (upper hg (hi hu) 0).1
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    | succ n ih =>
      rcases lt_or_ge n N with hl|hl
      · have ha : ((n+1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hl
        linarith [(upper hg (hi hu) (n+1)).1]
      · have ha := advance hg (hg.maps.iterate n (hi hu)) (hN n hl hg _ hu)
        rw [iterate_succ_apply',Nat.cast_succ];linarith
  · linarith [(upper hg (hi hu) n).2,Nat.cast_nonneg (α := ℝ) N]

theorem uniform_left (hk : IsCompact K) (hi : K ⊆ X) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {f S g}, Branch f S g → ∀ u ∈ K,
      (project (g^[n] u)).re < R := by
  obtain ⟨C,_,hC⟩ := linear_escape hk hi
  obtain ⟨N,hN⟩ := exists_nat_gt ((C-R)/5)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro f S g hg u hu
  have ht : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith [(hC hg u hu n).1]

end LeanLibrary.SheetEscape
