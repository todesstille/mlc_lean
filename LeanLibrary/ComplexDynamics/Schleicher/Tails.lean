module

public import LeanLibrary.ComplexDynamics.Schleicher.Transport

/-! An obstruction at every sufficiently deep level of a shrinking tower. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier LeanLibrary.FiniteCutCore
open LeanLibrary.FiniteSeparation LeanLibrary.CriticalVisits
variable {K E C : Set ℂ}
open LeanLibrary.MovingReturnBoundary LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.ReturnMembership
open LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ExteriorLogarithm
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait LeanLibrary.RationalAttachments
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {S : ∀ i, LevelSector p B' θ roots i}

theorem deep_excludes_cusp (hx : DeepReturns x) : (1/4:ℂ) ∉ periodicFiber x := by
  obtain ⟨α,β,m,r,hw,_,ht,hn⟩ := deep_nonroot hx 0
  let Q : Root := ⟨r,m+1,(root_portrait hw).1⟩
  have g : Q ≠ cusp := (Root.nontrivial (P := Q)).mp (wake_long hw)
  have hc : x ∈ Q.locus := by rwa [Q.locus_eq hw]
  have hb : x ∈ side g := by
    rw [← Q.range_onM] at hc
    obtain ⟨y,rfl⟩ := hc
    exact on_side g y hn
  have he : (1/4:ℂ) ∉ side g := fun h => beyond_cardioid (frame g).wake h rfl
  exact fun h => h.2 ((periodic_iff (Q.locus_subset hc) cusp_parameter).mpr
    ⟨Q,g,hn,(nontrivial_root Q.parabolic (wake_long hw)).symm,fun hh => he (hh.mp hb)⟩)

theorem tail_deep (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j)
    (i : ℕ) : DeepReturns (levelMap S i x) := by
  obtain ⟨T⟩ := tower_exists (shifted_chain h S i)
  apply deep_of_levels (shifted_chain h S i) T
  intro k
  rw [← whole_level_image h S i T k]
  exact mem_image_of_mem _ (hx _)

theorem tail_periodic_iff (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j)
    (i : ℕ) :
    periodicFiber x ⊆ {x} ↔ periodicFiber (levelMap S i x) ⊆ {levelMap S i x} := by
  let d : mandelbrotSet := ⟨levelMap S i x,
    StraightensTo.target (levelMap_spec (hx i)) (S i).data.wake⟩
  have he : ((towerRoot S i).onM d:ℂ) = x := ((towerRoot S i).onM_iff d x).mpr
    (((towerRoot S i).wake_action (S i).data.wake).mpr (levelMap_spec (hx i)))
  have ht := deep_periodic_iff (towerRoot S i) d (tail_deep h hx i)
  rwa [he] at ht

/-- A witness in the original plane. Its critical orbit hits the
specific marked cycle, of exact period pᵢ, at a multiple of pᵢ₊₁. -/
def HitsMark (S : ∀ i, LevelSector p B' θ roots i) (i : ℕ) (z : ℂ) : Prop :=
  z ∈ levelLocus S i ∧ z ≠ roots i ∧
  minimalPeriod (quadraticMap z) ((S i).f z) = p i ∧
  ∃ k : ℕ, (quadraticMap z)^[p (i+1)*(k+1)] z = (S i).f z

theorem level_obstruction (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j)
    (he : ¬ periodicFiber x ⊆ levelLocus S i) :
    ∃ z ∈ periodicFiber x, HitsMark S i z := by
  have hw := (S i).data.wake
  have hm := ((return_locus_compact hw).2.1 (hx i)).1
  obtain ⟨z,hz,ht,hf⟩ := first_contact hw (periodic_connected hm).isPreconnected
    (periodic_compact hm) (fun _ hz => hz.1) (mem_periodic hm) (hx i) he
  let d : mandelbrotSet := ⟨levelMap S i x,StraightensTo.target (levelMap_spec (hx i)) hw⟩
  let P := towerRoot S i
  have hd : (P.onM d:ℂ) = x := (P.onM_iff d x).mpr
    ((P.wake_action hw).mpr (levelMap_spec (hx i)))
  have hn : z ≠ roots i := by
    intro he'
    have h' : (P.onM ⟨1/4,cusp_parameter⟩:ℂ) ∈ periodicFiber (P.onM d) := by
      rw [hd,P.onM_cusp]
      exact (show P.point = z from he'.symm) ▸ hz
    exact deep_excludes_cusp (tail_deep h hx i)
      ⟨cusp_parameter,mt (periodic_tuning P d ⟨1/4,cusp_parameter⟩).mpr h'.2⟩
  obtain ⟨k,hk⟩ := hf.resolve_left hn
  have ho := (((return_locus_iff hw).mp ht).resolve_left hn).1
  refine ⟨z,hz,ht,hn,(little_data (S := S) (i := i) ht hn).1,k,?_⟩
  rw [(S i).length,iterate_mul,(S i).data.branch.label ho]
  exact hk

theorem persistent_outside (h : SatelliteChain p B' θ roots)
    (hx : ∀ j, x ∈ levelLocus S j) (hn : ¬ periodicFiber x ⊆ ⋂ j, levelLocus S j) :
    ∀ᶠ i in atTop, ∃ z ∈ periodicFiber x, HitsMark S i z := by
  have he : ¬ ∀ i, periodicFiber x ⊆ levelLocus S i := fun ht => hn (subset_iInter ht)
  obtain ⟨i,hi⟩ := not_forall.mp he
  filter_upwards [eventually_ge_atTop i] with j hj
  exact level_obstruction h hx fun hh => hi (hh.trans (level_nesting h S hj))

/-- In a singleton intersection, a nontrivial periodic fiber forces
a hit at **every sufficiently deep level**, possibly at different
parameters. This concerns nontriviality of a fiber, not failure of MLC. -/
theorem persistent_hits (h : SatelliteChain p B' θ roots)
    (hs : (⋂ j, levelLocus S j) = {x}) (hn : ¬ periodicFiber x ⊆ {x}) :
    ∀ᶠ i in atTop, ∃ z ∈ periodicFiber x, HitsMark S i z := by
  have hx : ∀ j, x ∈ levelLocus S j := mem_iInter.mp (hs.symm.subset (mem_singleton x))
  exact persistent_outside h hx (by rwa [hs])

theorem HitsMark.tail (h : SatelliteChain p B' θ roots) (hz : HitsMark S i z) :
    ∀ᶠ n in atTop, minimalPeriod (quadraticMap z) ((quadraticMap z)^[n] z) = p i := by
  obtain ⟨_,_,hp,k,hk⟩ := hz
  have hh : (S i).f z ∈ periodicPts (quadraticMap z) :=
    ⟨_,hp.symm ▸ all_positive h i,isPeriodicPt_minimalPeriod _ _⟩
  filter_upwards [eventually_ge_atTop (p (i+1)*(k+1))] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,iterate_add_apply,hk,minimalPeriod_apply_iterate hh,hp]

theorem HitsMark.unique_level (h : SatelliteChain p B' θ roots) {j : ℕ}
    (hi : HitsMark S i z) (hj : HitsMark S j z) : i = j := by
  obtain ⟨_,h₁,h₂⟩ := ((hi.tail h).and (hj.tail h)).exists
  exact (all_strict h (all_positive h)).injective (h₁.symm.trans h₂)

theorem HitsMark.contact (hz : HitsMark S i z) :
    levelMap S i z ∈ contactParameters ∧ levelMap S i z ≠ 1/4 := by
  obtain ⟨ht,hn,_,k,hk⟩ := hz
  have hw := (S i).data.wake
  have ho := (((return_locus_iff hw).mp ht).resolve_left hn).1
  have hs := levelMap_spec ht
  rw [(S i).length,iterate_mul,(S i).data.branch.label ho] at hk
  exact ⟨straighten_contact hw hs (Or.inr ⟨k,hk⟩),fun h => hn (hs.cusp.mp h)⟩


end LeanLibrary.Schleicher
