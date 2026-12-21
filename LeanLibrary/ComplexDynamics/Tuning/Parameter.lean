module

public import LeanLibrary.ComplexDynamics.Tuning.Cardioid

/-! Single-valued straightening on the full orbit locus, with the cusp convention at the root. -/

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

open LeanLibrary.CanonicalRays LeanLibrary.CardioidPortrait LeanLibrary.ClosedComponents

/-- The non-root clause uses the hybrid equivalence on the critical-value
phase. The two phases agree by `Surgery.compare_phases`. -/
def StraightensTo (α β : ℝ) (m : ℕ) (w c d : ℂ) : Prop :=
  (c = w ∧ d = 1/4) ∨ (c ≠ w ∧ c ∈ returnLocus α β m w ∧
    ∃ y U D V, Geometry c α β m (wakeMark α c) y U D V ∧
      ∃ H, Realizes ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d H)

theorem StraightensTo.source (h : StraightensTo α β m w c d) (hw : WakeData α β m w) :
    c ∈ returnLocus α β m w := by
  rcases h with ⟨rfl,_⟩ | ⟨_,hc,_⟩
  · exact (return_locus_compact hw).2.2
  · exact hc

theorem StraightensTo.unique (h : StraightensTo α β m w c d) (hw : WakeData α β m w)
    (h' : StraightensTo α β m w c t) : d = t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,hc,y,U,D,V,M,H,hH⟩
  · exact ((h'.resolve_right fun h => h.1 rfl).2).symm
  obtain ⟨_,_,u,A,B,W,N,G,hG⟩ := h'.resolve_left fun h => hne h.1
  obtain rfl := (M.unique_piece N.marked).2.2
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hk := (M.tests hw ho).2.2.mp hc
  rw [M.thick.exactSet] at hk
  exact (hH.unique hk hG).1

theorem exists_parameter (hw : WakeData α β m w) (hc : c ∈ returnLocus α β m w) :
    ∃ d ∈ mandelbrotSet, StraightensTo α β m w c d := by
  by_cases hn : c = w
  · exact ⟨_,cusp_parameter,Or.inl ⟨hn,rfl⟩⟩
  obtain ⟨y,U,D,V,M,d,⟨hd,H,G,hH,_⟩,_⟩ := milnor_straightening hw hc hn
  rw [M.thick.exactSet] at hH
  exact ⟨d,hd,Or.inr ⟨hn,hc,y,U,D,V,M,H,hH⟩⟩

theorem StraightensTo.target (h : StraightensTo α β m w c d) (hw : WakeData α β m w) :
    d ∈ mandelbrotSet := by
  obtain ⟨t,ht,he⟩ := exists_parameter hw (h.source hw)
  exact (he.unique hw h) ▸ ht

/-- This defines a map without asserting injectivity or continuity on the
entire return locus. -/
def parameter (hw : WakeData α β m w) (c : returnLocus α β m w) : mandelbrotSet :=
  ⟨(exists_parameter hw c.property).choose,(exists_parameter hw c.property).choose_spec.1⟩

theorem parameter_spec (hw : WakeData α β m w) (c : returnLocus α β m w) :
    StraightensTo α β m w c (parameter hw c) :=
  (exists_parameter hw c.property).choose_spec.2

theorem parameter_iff (hw : WakeData α β m w) (c : returnLocus α β m w) :
    (parameter hw c : ℂ) = d ↔ StraightensTo α β m w c d :=
  ⟨fun h => h ▸ parameter_spec hw c,fun h => (parameter_spec hw c).unique hw h⟩

theorem diskChart_inj (hF : DiskChart (m+1) J F) : InjOn F closedDisk := by
  obtain ⟨e,he⟩ := hF.homeo
  intro u hu v hv h
  have he' : e ⟨u,hu⟩ = e ⟨v,hv⟩ :=
    Subtype.ext ((he ⟨u,hu⟩).trans (h.trans (he ⟨v,hv⟩).symm))
  exact congrArg Subtype.val (e.injective he')

theorem diskChart_mem (hF : DiskChart (m+1) J F) (ht : t ∈ closedDisk) :
    F t ∈ closure J := by
  obtain ⟨e,he⟩ := hF.homeo
  exact he ⟨t,ht⟩ ▸ (e ⟨t,ht⟩).property

/-- On the full closed component the actual straightening parameter is
the quadratic parameter with the same multiplier, down to the cusp. -/
theorem parameter_formula (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hj : closure J ⊆ returnLocus α β m w) (hF : DiskChart (m+1) J F)
    (h1 : F 1 = w) (ht : t ∈ closedDisk) :
    StraightensTo α β m w (F t) d ↔ d = cardioidParam t := by
  have hcalc : ∀ u, StraightensTo α β m w (F t) u → u = cardioidParam t := by
    rintro u (⟨he,rfl⟩ | ⟨_,_,y,U,D,V,M,H,hH⟩)
    · have heq := diskChart_inj hF ht (by simp [closedDisk] : (1:ℂ) ∈ closedDisk) (he.trans h1.symm)
      rw [heq,at_cusp]
    · obtain ⟨z,hz,hp,hv,_⟩ := central_multiplier hw hr hj hF ht M
      rw [← M.thick.exactSet] at hH
      exact (fixed_parameter M.restriction.1.1 hH hz hp hv (disk_norm ht)).2
  obtain ⟨u,_,hu⟩ := exists_parameter hw (hj (diskChart_mem hF ht))
  exact ⟨hcalc d,fun he => (he.trans (hcalc u hu).symm).symm ▸ hu⟩

end LeanLibrary.Tuning
