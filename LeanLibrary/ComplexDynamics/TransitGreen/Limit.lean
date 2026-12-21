module

public import LeanLibrary.ComplexDynamics.TransitGreen.Potential

/-! TransitGreen — Limit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitGreen

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {u : ι → ℂ}

theorem parameter_convergence (hd : Tendsto d l atTop) (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => angle (d i) (u i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  filter_upwards [hd.eventually (PhaseTargets.angle_small (‖z‖+1) hr),
    hu.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi hu'
  exact (hi _ (mem_closedBall_zero_iff.mpr hu'.le)).1

theorem orbit_convergence (hd : Tendsto d l atTop) (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => turn (angle (d i) (u i)) * target (picture (d i) (u i))) l
      (𝓝 (trace z)) := by
  have hh : TendstoLocallyUniformly (fun i => picture (d i)) canonical l := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
    obtain ⟨V,hV,h⟩ := Metric.tendstoLocallyUniformly_iff.mp TransitOrigin.converges ε hε x
    exact ⟨V,hV,hd.eventually h⟩
  have hp := hh.tendsto_comp TransitOrigin.entire.continuous.continuousAt hu
  have ht := turn_jet.2.2.continuousAt.tendsto.comp (parameter_convergence hd hu)
  rw [turn_jet.2.1] at ht
  have hm := ht.mul ((hp.const_mul (27/16)).const_add (1/2))
  rw [one_mul] at hm
  exact hm

theorem moving_green (hd : Tendsto d l atTop) (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => scaled (d i) (u i)) l (𝓝 (green z)) := by
  have hc : Continuous param := by unfold param CardioidPortrait.cardioidParam turn;fun_prop
  have ha := hc.continuousAt.tendsto.comp (parameter_convergence hd hu)
  have he := continuous_green_pair.continuousAt.tendsto.comp
    (ha.prodMk_nhds (orbit_convergence hd hu))
  refine he.congr fun i => (finite_time _ _).symm

theorem full_limit : TendstoLocallyUniformly scaled green atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_
  exact ((continuous_green.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
    (moving_green tendsto_fst tendsto_snd)).mono_right (nhds_le_uniformity _)

end LeanLibrary.TransitGreen
