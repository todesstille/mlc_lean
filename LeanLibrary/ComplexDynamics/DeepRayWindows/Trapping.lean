module

public import LeanLibrary.ComplexDynamics.PhysicalRayClocks.Result

/-! One conjugacy threshold for all deep closed physical windows. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DeepRayWindows

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {p q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D V : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

/-- A finite test for entry into an arbitrary neighbourhood of the small
filled set. Only bounded potential and visits to the closed piece occur. -/
def test (c : ℂ) (U : Set ℂ) (m : ℕ) (η B : ℝ) (n : ℕ) :=
  (potential c ⁻¹' Icc 0 (η^n*B)) ∩
    ⋂ i < n, (((quadraticMap c)^[m+1])^[i] ⁻¹' closure U)

theorem closed (c : ℂ) (U : Set ℂ) (m : ℕ) (η B : ℝ) (n : ℕ) :
    IsClosed (test c U m η B n) := by
  apply (isClosed_Icc.preimage (continuous_potential c)).inter
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_closure.preimage (((continuous_quadraticMap c).iterate _).iterate _)

theorem test_iff : z ∈ test c U m η B n ↔
    potential c z ∈ Icc 0 (η^n*B) ∧ ∀ i < n, ((quadraticMap c)^[m+1])^[i] z ∈ closure U := by
  simp only [test,mem_inter_iff,mem_preimage,mem_iInter]

theorem test_anti (hp : 0 < η) (hs : η < 1) (hb : 0 ≤ B) :
    Antitone (test c U m η B) := by
  intro i j hij z hz
  obtain ⟨hl,hu⟩ := test_iff.mp hz
  exact test_iff.mpr ⟨⟨hl.1,hl.2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le hs.le hij) hb)⟩,
    fun k hk => hu _ (hk.trans_le hij)⟩

theorem eventual (hc : c ∈ mandelbrotSet) (hp : 0 < η) (hs : η < 1) (hb : 0 ≤ B)
    (ho : IsOpen J₀) (hj : trapped c (m+1) U ⊆ J₀) :
    ∀ᶠ n in atTop, test c U m η B n ⊆ J₀ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hs).mul_const B
  rw [zero_mul] at ht
  have ha := test_anti (c:=c) (U:=U) (m:=m) hp hs hb
  have hk := (compact_low (chosen_chart hc) isClosed_univ).inter_right ho.isClosed_compl
  obtain ⟨n,hn⟩ := hk.elim_directed_cover (fun n => (test c U m η B n)ᶜ)
    (fun n => (closed ..).isOpen_compl) (by
      intro z hz
      by_contra ht'
      have h (n : ℕ) := test_iff.mp (show z ∈ test c U m η B n by
        by_contra hn
        exact ht' (mem_iUnion.mpr ⟨n,hn⟩))
      apply hz.2
      apply hj
      refine ⟨potential_zero.mp (le_antisymm (ge_of_tendsto' ht fun n => (h n).1.2) (h 0).1.1),
        fun i => (h (i+1)).2 i i.lt_succ_self⟩)
    (fun i j => ⟨max i j,compl_subset_compl.mpr (ha (le_max_left ..)),
      compl_subset_compl.mpr (ha (le_max_right ..))⟩)
  filter_upwards [eventually_ge_atTop n,ht.eventually (gt_mem_nhds one_pos)] with k hnk h₁
  intro z hz
  by_contra ht'
  exact hn ⟨⟨mem_univ _,(test_iff.mp hz).1.2.trans (le_of_lt h₁)⟩,ht'⟩ (ha hnk hz)

end LeanLibrary.DeepRayWindows
