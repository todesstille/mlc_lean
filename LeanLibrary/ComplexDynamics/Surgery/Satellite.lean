module

public import LeanLibrary.ComplexDynamics.Surgery.Comparison
public import LeanLibrary.ComplexDynamics.SatelliteNesting.Result

/-! Straightening satellite towers and comparing direct and iterated straightening. -/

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

open LeanLibrary.SimplePhases LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
  LeanLibrary.SatelliteWakeMark LeanLibrary.TowerCriticalVisits LeanLibrary.TrappedReturn
  LeanLibrary.CriticalRenormalization LeanLibrary.SatelliteSimplicity LeanLibrary.DirectMotion
variable {n : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector n B θ roots i}

theorem point_chart (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    ∃ d H, Realizes ((quadraticMap c)^[n (i+1)]) (little S i c) d H ∧
      d ∈ mandelbrotSet ∧ H 0 = 0 := by
  obtain ⟨hr,_,hz,hc,_⟩ := little_properties ht hne
  obtain ⟨d,H,h⟩ := realizes_of_restriction hr
  refine ⟨d,H,h,(connected_iff h.hybrid).mp hc,?_⟩
  have hh := h.topological
  rw [(S i).length] at hh
  exact straightening_zero hh hz

theorem value_chart (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    ∃ d H, Realizes ((quadraticMap c)^[n (i+1)]) (valueSet S i c) d H ∧
      d ∈ mandelbrotSet ∧ H c = d := by
  obtain ⟨_,_,_,_,_,G,_⟩ := little_data ht hne
  have he : ∃ D V, QuadraticLike ((quadraticMap c)^[n (i+1)]) D V ∧
      staysIn ((quadraticMap c)^[n (i+1)]) D = valueSet S i c := by
    rw [value_eq G,(S i).length]
    exact ⟨_,_,G.restriction.1,G.thick.exactSet⟩
  obtain ⟨d,H,h⟩ := realizes_of_restriction he
  obtain ⟨he,hd,_⟩ := old_vertex ht hne h.topological
  exact ⟨d,H,h,hd,he⟩

theorem point_composition (h : SatelliteChain n B θ roots)
    (ht : c ∈ levelLocus S j) (hne : c ≠ roots j) (hij : i < j)
    (hi : Realizes ((quadraticMap c)^[n (i+1)]) (little S i c) t H)
    (hj : Realizes ((quadraticMap c)^[n (j+1)]) (little S j c) e G) :
    let r := (quadraticMap t)^[n (j+1) / n (i+1)]
    let L := H '' little S j c
    (∃ J, Realizes r L e J) ∧
    ∀ d J, Realizes r L d J → d = e ∧ ∀ z ∈ little S j c, J (H z) = G z := by
  obtain ⟨_,_,_,hr,_⟩ := relative_return h ht hne hij hi.topological
  exact hi.compose hj (little_nesting h ht hne hij.le) (little_properties ht hne).2.2.2.1
    (level_composition h ht hne hij hi.topological hj.topological) hr

theorem value_composition_hybrid (h : SatelliteChain n B θ roots)
    (ht : c ∈ levelLocus S j) (hne : c ≠ roots j) (hij : i < j)
    (hi : Realizes ((quadraticMap c)^[n (i+1)]) (valueSet S i c) t H)
    (hj : Realizes ((quadraticMap c)^[n (j+1)]) (valueSet S j c) e G) :
    let r := (quadraticMap t)^[n (j+1) / n (i+1)]
    let L := H '' valueSet S j c
    (∃ J, Realizes r L e J) ∧
    ∀ d J, Realizes r L d J → d = e ∧ ∀ z ∈ valueSet S j c, J (H z) = G z := by
  obtain ⟨_,_,_,_,_,_,hr,_,_,he⟩ := value_composition h ht hne hij hi.topological
  have hc : IsConnected (valueSet S j c) :=
    (little_properties ht hne).2.2.2.1.image _ (differentiable_quadraticMap c).continuous.continuousOn
  exact hi.compose hj (image_mono (little_nesting h ht hne hij.le)) hc
    (he _ _ hj.topological) hr

/-- Simultaneous straightening at every level. The equality for every
relative chart holds on the whole deeper filled set. The only parameter
assumption is passage of the orbit tests at all levels. -/
theorem tower (h : SatelliteChain n B θ roots) (ht : ∀ i, c ∈ levelLocus S i) :
    ∃ (d : ℕ → ℂ) (Φ : ℕ → ℂ ≃ₜ ℂ), ∀ i,
      Realizes ((quadraticMap c)^[n (i+1)]) (little S i c) (d i) (Φ i) ∧
      Φ i 0 = 0 ∧ d i ∈ mandelbrotSet ∧
      Injective (fun j : ℕ => (quadraticMap (d i))^[j] (0 : ℂ)) ∧
      Antitone (fun j => Φ i '' little S j c) ∧
      ∀ j, i < j →
        let q := n (j+1) / n (i+1)
        let L := Φ i '' little S j c
        SimplyRenormalizable q (d i) ∧
        (∃ J, Realizes ((quadraticMap (d i))^[q]) L (d j) J) ∧
        ∀ e J, Realizes ((quadraticMap (d i))^[q]) L e J →
          e = d j ∧ ∀ z ∈ little S j c, J (Φ i z) = Φ j z := by
  have hn (j : ℕ) := (earlier_level h (ht (j+1)) (Nat.lt_succ_self j)).2
  choose d Φ he using fun i => point_chart (ht i) (hn i)
  refine ⟨d,Φ,fun i => ?_⟩
  obtain ⟨hd,h0,ha,hr⟩ := straightened_tower h ht (he i).1.topological
  exact ⟨(he i).1,(he i).2.2,hd,h0,ha,fun j hij =>
    ⟨hr j hij,point_composition h (ht j) (hn j) hij (he i).1 (he j).1⟩⟩

end LeanLibrary.Surgery
