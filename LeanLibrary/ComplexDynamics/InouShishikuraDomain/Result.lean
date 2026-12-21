module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Ellipse
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Regular
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.OpenMap
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Origin
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Missing
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Source
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Model
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.ModelJets
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Normalizer
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Outer
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Classification
public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Simple

public section
noncomputable section

namespace LeanLibrary.InouShishikuraDomain

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

variable {h φ : ℂ → ℂ} {w z : ℂ}

theorem domain_open : IsOpen domainV := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨v,hv,rfl⟩
  · obtain ⟨ha,hn,he,hs⟩ := disk_origin
    have hg := regular_image (ball_mem_nhds 0 zero_lt_one) ha hn
    rw [he] at hg
    exact mem_of_superset hg hs
  · obtain ⟨ho,hp,hm⟩ := exterior_open
    obtain ⟨ha,hn⟩ := rational_regular (w := v) (fun h => hv (by rw [h]; exact hm))
      (fun h => hv (by rw [h]; exact hp))
    exact mem_of_superset (regular_image (ho.mem_nhds hv) ha hn) (subset_insert _ _)

theorem model_germ (r : Represents h φ) (hz : z ∈ domainV) :
    h ∘ φ =ᶠ[𝓝 z] model := by
  filter_upwards [domain_open.mem_nhds hz] with y hy
  exact r.equation hy

theorem analytic_model (r : Represents h φ) (hz : z ∈ domainV) :
    AnalyticAt ℂ h (φ z) ∧ deriv h (φ z) * deriv φ z = (1+z)*(1+3*z) := by
  obtain ⟨ha,hn⟩ := normal_regular r.normal domain_open hz
  obtain ⟨hm,hd⟩ := model_deriv z
  rw [← hd]
  exact transfer_model ha hn hm (model_germ r hz)

theorem only_critical (r : Represents h φ) (hw : w ∈ φ '' domainV) :
    AnalyticAt ℂ h w ∧ (deriv h w = 0 ↔ w = criticalPoint φ) := by
  obtain ⟨z,hz,rfl⟩ := hw
  obtain ⟨ha,hd⟩ := analytic_model r hz
  exact ⟨ha,critical_iff r.normal hz rfl source_mem excluded_point hd
    (normal_regular r.normal domain_open hz).2⟩

theorem simple_critical (r : Represents h φ) :
    criticalPoint φ ∈ φ '' domainV ∧ h (criticalPoint φ) = criticalValue ∧
    deriv h (criticalPoint φ) = 0 ∧ deriv (deriv h) (criticalPoint φ) ≠ 0 := by
  have hc : criticalPoint φ ∈ φ '' domainV := ⟨_,source_mem,rfl⟩
  obtain ⟨ha,hd⟩ := only_critical r hc
  have he := hd.mpr rfl
  exact ⟨hc,(r.equation source_mem).trans critical_jets.1,he,
    transfer_simple (normal_regular r.normal domain_open source_mem).1 ha he
      (model_germ r source_mem) critical_jets.2.2⟩

end LeanLibrary.InouShishikuraDomain
