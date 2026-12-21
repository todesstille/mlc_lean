module

public import LeanLibrary.ComplexDynamics.Tuning.Descendants

/-! Injectivity on the union of closed components along any one satellite chain. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.TowerCriticalVisits LeanLibrary.RationalAttachments
open LeanLibrary.CanonicalRays LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}

/-- The nonrepelling cycle determines both its least period and its
multiplier. The critical cycle and period one are included. -/
theorem unique_label (hm : 0 < m) (hn : 0 < n)
    (ht : t ∈ closedDisk) (hu : w ∈ closedDisk)
    (he : LeanLibrary.ClosedComponents.Realizes m c t)
    (he' : LeanLibrary.ClosedComponents.Realizes n c w) : m = n ∧ t = w := by
  obtain ⟨x,hx,hv⟩ := he
  obtain ⟨y,hy,hv'⟩ := he'
  have ha (ht' : ‖t‖ < 1) : Attracts m c x := ⟨hm,hx,hv.symm ▸ ht'⟩
  have hb (hu' : ‖w‖ < 1) : Attracts n c y := ⟨hn,hy,hv'.symm ▸ hu'⟩
  rcases (disk_norm ht).eq_or_lt with ht' | ht' <;>
    rcases (disk_norm hu).eq_or_lt with hu' | hu'
  · have hnx : NeutralReturn m c x :=
      ⟨hm,hx ▸ iterate_minimalPeriod,hv.symm ▸ ht'⟩
    have hny : NeutralReturn n c y :=
      ⟨hn,hy ▸ iterate_minimalPeriod,hv'.symm ▸ hu'⟩
    obtain ⟨j,_,he⟩ := same_neutral_orbit hnx hny
    have hp : m = n := hx.symm.trans (he ▸ (minimalPeriod_apply_iterate
      (show y ∈ periodicPts (quadraticMap c) from ⟨n,hn,hny.fixed⟩) j).trans hy)
    cases hp
    exact ⟨rfl,hv.symm.trans ((same_return_value hnx hny).trans hv')⟩
  · exact ((neutral_boundary hm ht' ⟨x,hx,hv⟩).2 (locus_interior n ⟨y,hb hu'⟩)).elim
  · exact ((neutral_boundary hn hu' ⟨y,hy,hv'⟩).2 (locus_interior m ⟨x,ha ht'⟩)).elim
  · have horb := eq_iterate_of_isAttractingPeriodicPt_quadraticMap
      (paper_attracting (ha ht')) (paper_attracting (hb hu'))
    have hp := same_period (ha ht') (hb hu') horb
    cases hp
    exact ⟨rfl,hv.symm.trans ((same_value (ha ht') horb).trans hv')⟩

/-- At a joint root use the preceding component, so that the cycle always
has its exact period. At the first root the cusp convention applies. -/
theorem choose_level (h : SatelliteChain p B θ roots)
    (hc : c ∈ ⋃ j ≥ i, closure (B (j+1))) :
    ∃ j ≥ i, c ∈ closure (B (j+1)) ∧ (j ≠ i → c ≠ roots j) := by
  let P := fun j => i ≤ j ∧ c ∈ closure (B (j+1))
  have he : ∃ j, P j := by
    obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hc
    exact ⟨j,hj,hc⟩
  classical
  obtain ⟨hl,hm⟩ := Nat.find_spec he
  refine ⟨Nat.find he,hl,hm,?_⟩
  generalize hj : Nat.find he = j at *
  intro hn hr
  have hh : i ≤ j-1 ∧ j-1 < j ∧ j-1+1 = j := by omega
  have hprev : P (j-1) := ⟨hh.1,by rw [hh.2.2,hr]; exact (h.attaches j).2.1.1⟩
  have hi := Nat.find_min' he hprev
  rw [hj] at hi
  exact hh.2.1.not_ge hi

theorem level_unique (h : SatelliteChain p B θ roots)
    (hc : c ∈ ⋃ j ≥ i, closure (B (j+1))) (hw : w ∈ ⋃ j ≥ i, closure (B (j+1)))
    (hg : LevelGraph S i c d) (hg' : LevelGraph S i w d) : c = w := by
  obtain ⟨j,hj,hc,hn⟩ := choose_level h hc
  obtain ⟨k,hk,hw,hm⟩ := choose_level h hw
  obtain ⟨F,hF,h1⟩ := rooted_chart (S j).data.root
  obtain ⟨t,ht,htc,hl⟩ := descendant_label h hg hj hc hn hF h1
  obtain ⟨G,hG,h2⟩ := rooted_chart (S k).data.root
  obtain ⟨u,hu,_,hl'⟩ := descendant_label h hg' hk hw hm hG h2
  have hp := all_positive h
  have hs := all_strict h hp
  have hpos (j : ℕ) (hj : i ≤ j) :=
    Nat.div_pos (hs.monotone (Nat.succ_le_succ hj)) (hp (i+1))
  have heq := (unique_label (hpos _ hj) (hpos _ hk) ht hu hl hl').1
  have he := congrArg (p (i+1) * ·) heq
  rw [Nat.mul_div_cancel' (divides h (Nat.succ_le_succ hj)),
    Nat.mul_div_cancel' (divides h (Nat.succ_le_succ hk))] at he
  have hjk := Nat.succ.inj (hs.injective he)
  subst k
  obtain ⟨v,hv,hvw,hl''⟩ := descendant_label h hg' hk hw hm hF h1
  exact htc.symm.trans ((congrArg F (unique_label (hpos _ hj) (hpos _ hk) ht hv hl hl'').2).trans hvw)

/-- The domain is a countable union, without taking its closure. -/
theorem tail_parameter (h : SatelliteChain p B θ roots)
    (S : ∀ j, LevelSector p B θ roots j) (i : ℕ) :
    ∃ χ : (⋃ j ≥ i, closure (B (j+1)) : Set ℂ) → mandelbrotSet,
      Injective χ ∧ ∀ c, ∀ d : ℂ, (χ c : ℂ) = d ↔ LevelGraph S i c d := by
  let A : Set ℂ := ⋃ j ≥ i, closure (B (j+1))
  have hs : A ⊆ levelLocus S i := by
    intro c hc
    obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hc
    exact level_nesting h S hj (level_capture S j hc)
  let χ : A → mandelbrotSet := fun c =>
    parameter (S i).data.wake ⟨c,hs c.property⟩
  have he (c : A) (d : ℂ) : (χ c : ℂ) = d ↔ LevelGraph S i c d :=
    parameter_iff (S i).data.wake ⟨c,hs c.property⟩
  refine ⟨χ,?_,he⟩
  intro c w hc
  exact Subtype.ext (level_unique h c.property w.property ((he c _).mp (congrArg Subtype.val hc))
    ((he w _).mp rfl))

end LeanLibrary.Tuning
