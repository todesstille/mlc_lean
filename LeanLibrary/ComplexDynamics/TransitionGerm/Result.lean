module

public import LeanLibrary.ComplexDynamics.TransitionGerm.Iteration
public import LeanLibrary.ComplexDynamics.TransitionGerm.Accumulation
public import LeanLibrary.ComplexDynamics.TransitionGerm.Identity
public import LeanLibrary.ComplexDynamics.TransitionGerm.OneSide
public import LeanLibrary.ComplexDynamics.TransitionGerm.Shift
public import LeanLibrary.ComplexDynamics.TransitionGerm.Project
public import LeanLibrary.ComplexDynamics.TransitionGerm.Pull
public import LeanLibrary.ComplexDynamics.TransitionGerm.AtPoint
public import LeanLibrary.ComplexDynamics.TransitionGerm.Continuous

public section
noncomputable section

namespace LeanLibrary.TransitionGerm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep

variable {f R : ℂ → ℂ} {V U : Set ℂ} {P : PetalData f V} {a y : ℂ} {m k : ℕ}

theorem seam_germ (hc : Crossing P k y) (hr : AnalyticAt ℂ R (project P y))
    (he : Adjacent P R k y) : CommutesAt P R k y := by
  have ha := segment_analytic P.analytic hc.path
  have h1 := (project_regular P hc.start).1
  have h2 := (project_regular P hc.finish.1).1
  exact germ_identity (hr.comp h1) (h2.comp ha)
    (edge_equalities he (fun _ ho hy => open_accumulates ho hy))

theorem shifted_germ (ha : LeftPoint P a) (hm : Shift P a y m) (hc : Crossing P k y)
    (hg : CommutesAt P R k y) : CommutesAt P R (m+k) a := by
  have hd := segment_analytic P.analytic (segment_mono hm.2.2 P.domain)
  exact pull_germ hg (shift_continuous hm hd) (shift_germ (shift_nearby ha hc.start hm))

theorem restricted_of_analytic (h : AnalyticRestriction P k R U) : Restricted P k R U := by
  refine ⟨h.positive,?_⟩
  intro x hx hn
  obtain ⟨z,hc,hp,he⟩ := h.representatives x hx hn
  have hg := seam_germ hc (h.analytic _ (hp.symm ▸ hx)) he
  exact ⟨z,hc,hp,(commutes_point hg).trans (congrArg R hp)⟩

end LeanLibrary.TransitionGerm
