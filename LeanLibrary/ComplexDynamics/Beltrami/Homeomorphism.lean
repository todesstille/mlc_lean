module

public import LeanLibrary.ComplexDynamics.Beltrami.Control
public import LeanLibrary.ComplexDynamics.Beltrami.Approximation

/-! Global invertibility for measurable coefficients, including the endpoint solution class. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

theorem Data.enlarge {M : ℝ} (d : Data μ k R) (h : R ≤ M) : Data μ k M := by
  refine ⟨d.measurable,d.bound,?_⟩
  filter_upwards [d.outside] with z hz
  exact fun hn => hz (mt (fun hh => closedBall_subset_closedBall h hh) hn)

theorem Solution.homeomorphism (hF : Solution μ p F u v)
    (hk : k < 1) (d : Data μ k R) (hp : 2 ≤ p) :
    ∃ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = F := by
  obtain ⟨ν,hc,hb,hs,he⟩ := d.approximate
  choose f hg using fun n => regular_exists hk (hc n)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hs n)) (hb n)
  have hd (n : ℕ) : Data (ν n) k (R+1) :=
    ⟨(hc n).continuous.aestronglyMeasurable,.of_forall (hb n),
      .of_forall fun _ hz => notMem_support.mp (mt (fun h => hs n h) hz)⟩
  have hv := maps_stable hk (d.enlarge (le_add_of_nonneg_right zero_le_one)) hd he hg hp hF
  obtain ⟨r,q,B,hq,hr,hu⟩ := regular_control hk (R+1)
  have hf (n : ℕ) := hu (hd n) (hg n)
  obtain ⟨M,hM⟩ := controlled_bound (p:=r) (R:=R+1) (B:=B) (R+1) hq
  obtain ⟨r',q',B',hq',hr',hu'⟩ := regular_control hk M
  have hi (n : ℕ) : Controlled r' M B' (f n).symm := by
    obtain ⟨η,hη,hi⟩ := (hg n).inverse_data hk (hb n) (hs n) (hM (hf n))
    exact hu' hη hi
  exact homeo_limit hF.continuous hF.infinity hv hf hi hq hq'

/-- The compact-support measurable Riemann mapping theorem with principal
normalization. A single exponent and norm bound work for every disk and
every measurable coefficient with the prescribed essential bound. -/
theorem measurable_riemann_mapping (hk : k < 1) :
    ∃ (p q : ℝ≥0∞) (C : ℝ≥0), 2 < p ∧ p ≠ ∞ ∧ q < 2 ∧ p.HolderConjugate q ∧ k*C < 1 ∧
      ∀ {μ : ℂ → ℂ} {R : ℝ}, Data μ k R →
        ∃ (H : ℂ ≃ₜ ℂ) (u v : ℂ → ℂ), Solution μ p H u v ∧
          (eLpNorm v p volume).toReal ≤ (eLpNorm μ p volume).toReal / (1 - ↑(k*C)) ∧
          (eLpNorm u p volume).toReal ≤ C * (eLpNorm v p volume).toReal ∧
          ∀ w : ℂ, 2 * R ≤ ‖w‖ →
            ‖w‖ * ‖H w - w‖ ≤ 2 * Real.pi⁻¹ * ∫ z, ‖v z‖ := by
  obtain ⟨p,q,C,hp,ht,hq,hc,hn,hs⟩ := principal_exists hk
  refine ⟨p,q,C,hp,ht,hq,hc,hn,?_⟩
  intro μ R d
  obtain ⟨F,u,v,hf,hb⟩ := hs d
  obtain ⟨H,rfl⟩ := hf.homeomorphism hk d hp.le
  exact ⟨H,u,v,hf,hb⟩

end LeanLibrary.Beltrami
