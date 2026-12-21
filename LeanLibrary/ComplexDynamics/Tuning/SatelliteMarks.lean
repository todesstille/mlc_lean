module

public import LeanLibrary.ComplexDynamics.Tuning.MarkTransport

/-! Satellite marks on finite copies, including the last root, in every
straightening plane. The indices of the source and target need not be adjacent. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.TrappedReturn LeanLibrary.SatelliteNesting
open LeanLibrary.MarkedStraightening LeanLibrary.MilnorGeometry LeanLibrary.SatelliteTower
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedWake LeanLibrary.ReturnLocus
open LeanLibrary.RationalLanding LeanLibrary.ExternalUniformization LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParameterRays LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.FourRayReturn LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open CriticalRay

variable {α β : ℝ} {a b c d t x y z u v w : ℂ} {m n : ℕ}
  {U D V J : Set ℂ} {A : ℂ → ℂ} {G H : ℂ ≃ₜ ℂ}
open LeanLibrary.RayPersistence LeanLibrary.FullPrimaryPortrait LeanLibrary.PhaseCoincidence
open LeanLibrary.MovingRayTurn LeanLibrary.ClosedRay
variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j k : ℕ} {S : ∀ i, LevelSector p B θ roots i}
open LeanLibrary.RationalAttachments

/-- The mark has a single holomorphic branch across the whole copy.
Only the root of the last level can give a nonrepelling multiplier. -/
theorem finite_mark (h : SatelliteChain p B θ roots) (hc : c ∈ levelLocus S n)
    (hj : j ≤ n) :
    AnalyticAt ℂ (S j).f c ∧ AnalyticAt ℂ (levelMultiplier S j) c ∧
    minimalPeriod (quadraticMap c) ((S j).f c) = p j ∧ levelMultiplier S j c ≠ 1 ∧
    (1 < ‖levelMultiplier S j c‖ ∨
      j = n ∧ c = roots j ∧ levelMultiplier S j c = rotation (θ j)) := by
  have ht := level_nesting h S hj hc
  have hb := body_branch S j ((return_locus_compact (S j).data.wake).2.1 ht)
  have f := (S j).data.branch
  refine ⟨f.analytic c hb,f.multiplier c hb,f.exactPeriod c hb,f.simple c hb,?_⟩
  rcases hb with hr | ho
  · have he : j = n := hj.eq_of_not_lt fun hh => (earlier_level h hc hh).2 hr
    exact Or.inr ⟨he,hr,by rw [hr]; exact (S j).data.angle⟩
  · exact Or.inl (f.repelling _ ho)

/-- A hybrid realization on the value phase gives the same parameter
as the canonical straightening, with no restriction on the chart. -/
theorem chart_level (hi : c ∈ levelLocus S i) (hne : c ≠ roots i)
    (hH : Surgery.Realizes ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d H) :
    levelMap S i c = d := by
  obtain ⟨_,y,U,D,V,M,_⟩ := little_data hi hne
  have ho := (((return_locus_iff (S i).data.wake).mp hi).resolve_left hne).1
  rw [(S i).length, value_eq M] at hH
  refine (levelMap_iff hi).mpr (Or.inr ⟨hne,hi,y,U,D,V,?_,H,hH⟩)
  rw [← (S i).data.branch.label ho]
  exact M

/-- The rays and their common landing point are transported together,
even for the first mark after the cut and at the final root. -/
theorem marked_shift (h : SatelliteChain p B θ roots)
    (T : ShiftSectors S i) (hc : c ∈ levelLocus S (i+k+1))
    (hH : Surgery.Realizes ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d H) :
    levelMap S i c = d ∧ d ∈ levelLocus T k ∧
    (S (i+k+1)).f c ∈ valueSet S i c ∧ H ((S (i+k+1)).f c) = (T k).f d ∧
    AccessImage c d H (direction (S (i+k+1)).a) (direction (T k).a) ∧
    AccessImage c d H (direction (S (i+k+1)).b) (direction (T k).b) := by
  have hij : i < i+k+1 := by omega
  obtain ⟨hi,hne⟩ := earlier_level h hc hij
  have hd := chart_level hi hne hH
  have ht : d ∈ levelLocus T k := by
    rw [← hd,← whole_level_image h S i T k]
    exact mem_image_of_mem _ hc
  obtain ⟨_,y,U,D,V,M,_⟩ := little_data hi hne
  have hroot : roots (i+k+1) ∈ levelLocus S (i+k+1) :=
    (return_locus_compact (S (i+k+1)).data.wake).2.2
  obtain ⟨hr,hr'⟩ := earlier_level h hroot hij
  have hp : (S (i+k+1)).m+1 = ((S i).m+1)*((T k).m+1) := by
    rw [← (S (i+k+1)).length,← (S i).length,← (T k).length]
    exact (Nat.mul_div_cancel' (divides h (show i+1 ≤ i+k+1+1 by omega))).symm
  have hs := (S (i+k+1)).data
  have hg := (T k).data
  rw [(S i).length,value_eq M] at hH
  rw [value_eq M]
  exact ⟨hd,ht,transport_characteristic (S i).data.wake hs.wake hg.wake
    (S i).data.narrow hs.narrow hr' (levelMap_spec hr) hp M ((levelMap_iff hi).mp hd) hH
    (hs.portrait _ ((return_locus_compact hs.wake).2.1 hc))
    (hg.portrait _ ((return_locus_compact hg.wake).2.1 ht))⟩

/-- Simultaneous identification of **all** the later marked cycles in
one chart on any deeper finite copy. The period is the exact quotient,
not just a return time. -/
theorem marked_orbits (h : SatelliteChain p B θ roots)
    (T : ShiftSectors S i) (hc : c ∈ levelLocus S n)
    (hH : Surgery.Realizes ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d H)
    (hk : i+k+1 ≤ n) :
    minimalPeriod (quadraticMap d) (H ((S (i+k+1)).f c)) = p (i+k+1) / p (i+1) ∧
    ∀ l : ℕ, (quadraticMap c)^[p (i+1)*l] ((S (i+k+1)).f c) ∈ valueSet S i c ∧
      H ((quadraticMap c)^[p (i+1)*l] ((S (i+k+1)).f c)) =
        (quadraticMap d)^[l] ((T k).f d) := by
  obtain ⟨_,ht,hz,he,_⟩ := marked_shift h T (level_nesting h S hk hc) hH
  obtain ⟨hi,hne⟩ := earlier_level h hc (show i < n by omega)
  have hi' := value_invariant hi hne
  refine ⟨?_,fun l => ?_⟩
  · rw [he]
    exact (T k).data.branch.exactPeriod d
      (body_branch T k ((return_locus_compact (T k).data.wake).2.1 ht))
  · obtain ⟨_,_,hi'',he'⟩ := conjugate_power hH.topological
      ((differentiable_quadraticMap c).iterate _).continuous hi' l
    rw [iterate_mul,he' _ (hi'' hz),he]
    exact ⟨hi'.iterate l hz,rfl⟩

end LeanLibrary.Tuning
