module

public import LeanLibrary.ComplexDynamics.Surgery.Satellite
public import LeanLibrary.ComplexDynamics.Surgery.Transport

/-! The two marked phases of a Milnor return have one hybrid parameter. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet
  LeanLibrary.MarkedStraightening LeanLibrary.PolynomialLikeReturn
variable {K D V : Set ℂ} {P Q : ℂ[X]} {α β c : ℂ}

variable {L : Set ℂ} {e t : ℂ} {F G J : ℂ ≃ₜ ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
  LeanLibrary.SatelliteWakeMark LeanLibrary.TowerCriticalVisits LeanLibrary.TrappedReturn
  LeanLibrary.ClosedWake LeanLibrary.ReturnLocus LeanLibrary.PhaseCoincidence
  LeanLibrary.ExternalUniformization LeanLibrary.DirectMotion LeanLibrary.CriticalPhase
variable {x y w : ℂ} {m : ℕ} {a b : ℝ} {U : Set ℂ}

theorem compare_phases (M : Geometry c a b m x y U D V)
    (hk : IsConnected (staysIn ((quadraticMap c)^[m+1]) D))
    (hH : Realizes ((quadraticMap c)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D) t H)
    (hG : Realizes ((quadraticMap c)^[m+1])
      (staysIn ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D)) e G) :
    t = e ∧ ∀ z ∈ staysIn ((quadraticMap c)^[m+1]) D, H z = G ((quadraticMap c)^[m] z) := by
  obtain ⟨hr,hb,hc⟩ := M.transfer
  exact phase_compare hr (fun _ hz => hz 0) M.restriction.1.1.2.2.1.1 hb
    ((differentiable_quadraticMap c).iterate _).continuous.continuousOn
    (fun z hz => hz 1) hc hk hH hG

/-- At every non-root member, the two phase normalizations determine
one parameter of M. No assumption of an existing straightening map. -/
theorem milnor_straightening (h : WakeData a b m w) (ht : c ∈ returnLocus a b m w)
    (hne : c ≠ w) :
    ∃ y U D V, Geometry c a b m (wakeMark a c) y U D V ∧
      let F := (quadraticMap c)^[m+1]
      let K := staysIn F D
      let L := staysIn F (quadraticMap c ⁻¹' D)
      ∃! d : ℂ, d ∈ mandelbrotSet ∧ ∃ H G,
        Realizes F K d H ∧ Realizes F L d G ∧ H c = d ∧ G 0 = 0 ∧
        ∀ z ∈ K, H z = G ((quadraticMap c)^[m] z) := by
  obtain ⟨y,U,D,V,M,hv,hk,hp,_,hz,_⟩ := milnor_connected_return h ht hne
  obtain ⟨t,H,hH,hh,hm,hc⟩ := quadratic_straightening hv
  obtain ⟨e,G,hG,hg,hs,_⟩ := quadratic_straightening hp
  obtain ⟨rfl,he⟩ := compare_phases M hk ⟨hH,hh⟩ ⟨hG,hg⟩
  have ha := hk
  rw [M.thick.exactSet] at ha hm
  have hv' := value_normalization M.thick ((connected_iff_critical M.piece).mp ha) hm
  refine ⟨y,U,D,V,M,t,⟨hc.mp hk,H,G,⟨hH,hh⟩,⟨hG,hg⟩,hv',straightening_zero hs hz,he⟩,?_⟩
  rintro d ⟨_,H',_,h',_⟩
  exact (h'.unique hk ⟨hH,hh⟩).1

variable {n : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {S : ∀ i, LevelSector n B θ roots i}

/-- The critical point and the critical value give the same parameter
for any pair of normalized hybrid charts, with the original level labels. -/
theorem level_phases (ht : c ∈ levelLocus S i) (hne : c ≠ roots i)
    (hH : Realizes ((quadraticMap c)^[n (i+1)]) (valueSet S i c) t H)
    (hG : Realizes ((quadraticMap c)^[n (i+1)]) (little S i c) e G) :
    t = e ∧ ∀ z ∈ valueSet S i c, H z = G ((quadraticMap c)^[(S i).m] z) := by
  obtain ⟨_,_,_,_,_,M,hc⟩ := little_data ht hne
  rw [value_eq M,← M.thick.exactSet,(S i).length] at hH
  rw [little_eq M,← M.thick.exactSet,← stays_preimage,(S i).length] at hG
  rw [value_eq M,← M.thick.exactSet]
  apply compare_phases M _ hH hG
  rw [M.thick.exactSet]
  exact (connected_iff_critical M.piece).mpr hc

theorem level_parameter (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    let F := (quadraticMap c)^[n (i+1)]
    ∃! d : ℂ, d ∈ mandelbrotSet ∧ ∃ H G,
      Realizes F (valueSet S i c) d H ∧ Realizes F (little S i c) d G ∧
      H c = d ∧ G 0 = 0 ∧ (∀ z ∈ valueSet S i c, H z = G ((quadraticMap c)^[(S i).m] z)) ∧
      IsFixedPt (quadraticMap d) (H ((S i).f c)) ∧ IsConnected (filled d \ {H ((S i).f c)}) := by
  obtain ⟨t,H,hH,hd,hc⟩ := value_chart ht hne
  obtain ⟨e,G,hG,_,h0⟩ := point_chart ht hne
  obtain ⟨rfl,he⟩ := level_phases ht hne hH hG
  obtain ⟨_,_,_,hf,hs⟩ := old_vertex ht hne hH.topological
  refine ⟨t,⟨hd,H,G,hH,hG,hc,h0,he,hf,hs⟩,?_⟩
  rintro d ⟨_,_,_,_,h',_⟩
  exact (h'.unique (little_properties ht hne).2.2.2.1 hG).1

/-- Simultaneous charts in both phases, with the same sequence of
parameters. In the critical-value phase the old vertex stays marked,
and transport to every deeper return commutes on its entire filled set. -/
theorem two_phase_tower (h : SatelliteChain n B θ roots)
    (ht : ∀ i, c ∈ levelLocus S i) :
    ∃ (d : ℕ → ℂ) (Φ Ψ : ℕ → ℂ ≃ₜ ℂ), ∀ i,
      let F := (quadraticMap c)^[n (i+1)]
      let v := Ψ i ((S i).f c)
      Realizes F (little S i c) (d i) (Φ i) ∧
      Realizes F (valueSet S i c) (d i) (Ψ i) ∧
      d i ∈ mandelbrotSet ∧ Φ i 0 = 0 ∧ Ψ i c = d i ∧
      (∀ z ∈ valueSet S i c, Ψ i z = Φ i ((quadraticMap c)^[(S i).m] z)) ∧
      v ∈ filled (d i) ∧ IsFixedPt (quadraticMap (d i)) v ∧
      IsConnected (filled (d i) \ {v}) ∧
      ∀ j, i < j →
        let r := (quadraticMap (d i))^[n (j+1) / n (i+1)]
        let A := Φ i '' little S j c
        let B := Ψ i '' valueSet S j c
        (∃ J, Realizes r A (d j) J) ∧ (∃ J, Realizes r B (d j) J) ∧
        (∀ e J, Realizes r A e J → e = d j ∧ ∀ z ∈ little S j c, J (Φ i z) = Φ j z) ∧
        (∀ e J, Realizes r B e J → e = d j ∧ ∀ z ∈ valueSet S j c, J (Ψ i z) = Ψ j z) := by
  have hn (j : ℕ) := (earlier_level h (ht (j+1)) (Nat.lt_succ_self j)).2
  obtain ⟨d,Φ,hΦ⟩ := tower h ht
  have aux (i : ℕ) : ∃ J, Realizes ((quadraticMap c)^[n (i+1)]) (valueSet S i c) (d i) J := by
    obtain ⟨e,J,hJ,_⟩ := value_chart (ht i) (hn i)
    exact ⟨J,(level_phases (ht i) (hn i) hJ (hΦ i).1).1 ▸ hJ⟩
  choose Ψ hΨ using aux
  refine ⟨d,Φ,Ψ,fun i => ?_⟩
  obtain ⟨he,hd,hv,hf,hc⟩ := old_vertex (ht i) (hn i) (hΨ i).topological
  refine ⟨(hΦ i).1,hΨ i,hd,(hΦ i).2.1,he,
    (level_phases (ht i) (hn i) (hΨ i) (hΦ i).1).2,hv,hf,hc,fun j hij => ?_⟩
  obtain ⟨_,ha,ha'⟩ := (hΦ i).2.2.2.2.2 j hij
  obtain ⟨hb,hb'⟩ := value_composition_hybrid h (ht j) (hn j) hij (hΨ i) (hΨ j)
  exact ⟨ha,hb,ha',hb'⟩

end LeanLibrary.Surgery
