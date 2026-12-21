module

public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Infinity
public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Tail
public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Unique
public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Continuation
public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Outside
public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Image

public section
noncomputable section

namespace LeanLibrary.RayRatioAgreement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument

theorem ray_log_agreement {u r : ℂ} {R : ℝ} (hu : ‖u‖ = 1)
    (hl : ParameterLands u r) (hr : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ AgreesAway (closedTrace u r) r R ε := by
  obtain ⟨T,δ,ht,hd,hi,hf⟩ := separated_tail hu hl hr
  refine ⟨δ/4,by positivity,?_⟩
  intro a ha b hb L hc he hn
  obtain ⟨hg,hp⟩ := principal_far hd ha hb
  have hm := tail_trace (u := u) (r := r) ht
  have hs : ContinuousOn (parameterRay u) (Ici T) :=
    (parameter_ray_continuous hu).mono (fun _ hx => ht.trans_le hx)
  let G := fun z => Complex.log (pointRatio a b z)
  have heq : ∀ t ∈ Ici T, Complex.exp ((L ∘ parameterRay u) t) =
      Complex.exp ((G ∘ parameterRay u) t) :=
    fun _ hw => (he _ (hm hw)).trans (hp _ (hf hw)).symm
  have hi' := parameter_ray_infinity hu
  have he' := equal_near_infinity (hn.comp hi') ((ratio_limit a b).comp hi') heq
  have hu' := equal_on_tail (hc.comp hs hm) (hg.comp hs hf) heq he'
  intro z hz
  obtain ⟨t,hw,rfl⟩ := hi hz
  exact hu' hw

end LeanLibrary.RayRatioAgreement
