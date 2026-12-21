module

public import LeanLibrary.ComplexDynamics.Tuning.Central

/-! The full nonrepelling cycle of a descendant component after straightening an earlier level. -/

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

/-- Straightening at level i, with the original ray labels. -/
def LevelGraph (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (c d : ℂ) : Prop :=
  StraightensTo (S i).a (S i).b (S i).m (roots i) c d

theorem LevelGraph.chart (hg : LevelGraph S i c d) (hn : c ≠ roots i) :
    ∃ H, Surgery.Realizes ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d H := by
  obtain ⟨_,hc,_,_,_,_,M,H,hH⟩ := hg.resolve_left fun h => hn h.1
  obtain ⟨_,_,_,_,_,G,_⟩ := little_data (S:=S) (i:=i) hc hn
  have he := (G.unique_piece M.marked).2.2
  refine ⟨H,?_⟩
  rw [value_eq G,he,(S i).length]
  exact hH

theorem value_multiplier (hl : c ∈ levelLocus S i) (hn : c ≠ roots i)
    (hH : Surgery.Realizes ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d H)
    (hx : x ∈ valueSet S i c) (hp : 0 < p (i+1)) (hm : 0 < m)
    (hd : p (i+1) ∣ m) (he : minimalPeriod (quadraticMap c) x = m)
    (hv : value m (c,x) = t) (ht : t ∈ closedDisk) :
    minimalPeriod (quadraticMap d) (H x) = m/p (i+1) ∧ value (m/p (i+1)) (d,H x) = t := by
  refine ⟨divided_period hH.topological (value_invariant hl hn) hp hx he hd,?_⟩
  have hh : ((quadraticMap c)^[p (i+1)])^[m/p (i+1)] = (quadraticMap c)^[m] := by
    rw [← iterate_mul,Nat.mul_div_cancel' hd]
  have hfix : ((quadraticMap c)^[p (i+1)])^[m/p (i+1)] x = x := by
    rw [hh,← he,iterate_minimalPeriod]
  have hder : deriv (((quadraticMap c)^[p (i+1)])^[m/p (i+1)]) x = t := hh ▸ hv
  obtain ⟨_,_,_,_,_,M,_⟩ := little_data hl hn
  have hq := M.restriction.1.1
  rw [value_eq M,← M.thick.exactSet,← (S i).length] at hH hx
  rw [← (S i).length] at hq
  exact (realized_multiplier hq hH hx (Nat.div_pos (Nat.le_of_dvd hm hd) hp) hfix
    (by rw [hder]; exact disk_norm ht)).2.trans hder

/-- For an arbitrary gap in the tower we locate one point in the deeper
filled set. Its image under *each* earlier chart has the original
multiplier and the exact divided period. -/
theorem descendant_cycle (h : SatelliteChain p B θ roots)
    (hF : DiskChart ((S j).m+1) (B (j+1)) F) (h1 : F 1 = roots j)
    (ht : t ∈ closedDisk) (hne : t ≠ 1) :
    ∃ z ∈ valueSet S j (F t), minimalPeriod (quadraticMap (F t)) z = p (j+1) ∧
      value (p (j+1)) (F t,z) = t ∧
      ∀ i ≤ j, ∀ d H, Surgery.Realizes ((quadraticMap (F t))^[p (i+1)])
        (valueSet S i (F t)) d H →
        minimalPeriod (quadraticMap d) (H z) = p (j+1) / p (i+1) ∧
          value (p (j+1) / p (i+1)) (d,H z) = t := by
  have hc := level_capture S j (diskChart_mem hF ht)
  have hn : F t ≠ roots j := fun he => hne (diskChart_inj hF ht
    (by simp [closedDisk] : (1:ℂ) ∈ closedDisk) (he.trans h1.symm))
  obtain ⟨_,_,_,_,_,M,_⟩ := little_data hc hn
  obtain ⟨z,hz,_,hv,hp⟩ := central_multiplier (S j).data.wake (S j).data.root
    (level_capture S j) hF ht M
  rw [← (S j).length] at hv hp
  rw [M.thick.exactSet,← value_eq M] at hz
  refine ⟨z,hz,hp hne,hv,?_⟩
  intro i hij d H hH
  have he : F t ≠ roots i := by
    rcases hij.eq_or_lt with rfl | hlt
    · exact hn
    · exact (earlier_level h hc hlt).2
  have hk : valueSet S j (F t) ⊆ valueSet S i (F t) := image_mono (little_nesting h hc hn hij)
  exact value_multiplier (level_nesting h S hij hc) he hH (hk hz)
    (all_positive h _) (all_positive h _) (divides h (Nat.succ_le_succ hij)) (hp hne) hv ht

theorem descendant_label (h : SatelliteChain p B θ roots)
    (hg : LevelGraph S i c d) (hij : i ≤ j) (hc : c ∈ closure (B (j+1)))
    (hn : j ≠ i → c ≠ roots j) (hF : DiskChart ((S j).m+1) (B (j+1)) F)
    (h1 : F 1 = roots j) :
    ∃ t ∈ closedDisk, F t = c ∧
      LeanLibrary.ClosedComponents.Realizes (p (j+1) / p (i+1)) d t := by
  obtain ⟨e,he⟩ := hF.homeo
  obtain ⟨t,ht⟩ := e.surjective ⟨c,hc⟩
  have heq : F t = c := (he t).symm.trans (congrArg Subtype.val ht)
  refine ⟨t,t.property,heq,?_⟩
  subst c
  by_cases hu : (t : ℂ) = 1
  · have hr : F t = roots j := hu ▸ h1
    have hij' : j = i := by_contra fun hne => hn hne hr
    subst j
    have hd : d = 1/4 :=
      ((show StraightensTo _ _ _ _ _ _ from hg).resolve_right (fun k => k.1 hr)).2
    rw [hd,hu,Nat.div_self (all_positive h _)]
    have hf : IsFixedPt (quadraticMap (1/4)) (1/2) := by
      change ((1:ℂ)/2)^2 + 1/4 = 1/2
      norm_num
    refine ⟨1/2,minimalPeriod_eq_one_iff_isFixedPt.mpr hf,?_⟩
    change deriv (quadraticMap (1/4)) (1/2) = 1
    rw [deriv_quadraticMap]
    norm_num
  have hl := level_capture S j (diskChart_mem hF t.property)
  have he' : F t ≠ roots i := by
    rcases hij.eq_or_lt with rfl | hlt
    · exact fun hu' => hu (diskChart_inj hF t.property (by simp [closedDisk] : (1:ℂ) ∈ closedDisk)
        (hu'.trans h1.symm))
    · exact (earlier_level h hl hlt).2
  obtain ⟨H,hH⟩ := hg.chart he'
  obtain ⟨z,_,_,_,hz⟩ := descendant_cycle (S:=S) h hF h1 t.property hu
  exact ⟨H z,hz i hij d H hH⟩

end LeanLibrary.Tuning
