module

public import LeanLibrary.ComplexDynamics.NormalizerLimit.Bound

public import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-! Normalizers are sequentially compact in the analytic topology. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.NormalizerLimit

open LeanLibrary.InouShishikura LeanLibrary.SchlichtReciprocal
open LeanLibrary.StripSeed LeanLibrary.AbelSampling LeanLibrary.NormalizedTransit
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.SourceMotion LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikuraDomain LeanLibrary.CriticalInverse LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison
open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport
open Complex Function Set Filter Metric Topology

variable {φ : ℂ → ℂ} {α : ℕ → ℂ} {h : ℕ → ℂ → ℂ} {U : ℕ → ℂ → ℂ} {Z : ℂ → ℂ} {B : ℕ → ℝ}
variable {T : ℕ → Set ℂ} {M F G : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ} {S K : Set ℂ}
variable {r ε : ℝ} {P : ℕ → ℂ → Prop}

theorem normalizers (h : ∀ n, IsNormalizer (F n)) :
    ∃ (l : ℕ → ℕ) (φ : ℂ → ℂ), StrictMono l ∧ IsNormalizer φ ∧
      ∀ z ∈ domainV, Moves (F ∘ l) φ z := by
  have hb : TauCeti.IsLocallyBoundedOn (reciprocal ∘ F) domainV := by
    apply TauCeti.isLocallyBoundedOn_def.mpr
    intro K hi hk
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
    refine ⟨16+2*C,fun n z hz => (reciprocal_bound (h n) (hi hz)).trans ?_⟩
    gcongr; exact hC _ hz
  obtain ⟨l,g,hl,hg,ht⟩ := TauCeti.montel domain_open
    (fun n => (reciprocal_analytic (h n)).differentiableOn) hb
  have hz : g 0 = 1 := tendsto_nhds_unique (ht.tendsto_at origin)
    (tendsto_const_nhds.congr (fun n => (reciprocal_value (h (l n))).symm))
  have hn := TauCeti.hurwitz_forall_ne domain_open connected
    (Eventually.of_forall fun n => (reciprocal_analytic (h (l n))).differentiableOn) ht
    (Frequently.of_forall fun n _ hu => reciprocal_ne (h (l n)) hu)
    (fun he => one_ne_zero (hz.symm.trans (he 0 origin)))
  let φ (z : ℂ) := z / g z
  have ha : AnalyticOnNhd ℂ φ domainV :=
    fun z hu => analyticAt_id.div (hg.analyticOnNhd domain_open _ hu) (hn _ hu)
  have he : TendstoLocallyUniformlyOn (F ∘ l) φ atTop domainV := by
    apply (joint_iff domain_open ha.continuousOn).mp
    intro z hu
    have hc := (joint_iff domain_open hg.continuousOn).mpr ht z hu
    refine (point_limit.div (show Tendsto _ _ _ from hc) (hn _ hu)).congr ?_
    intro p
    exact formula (h (l p.1)) p.2
  have hv : ∀ z ∈ domainV, Moves (F ∘ l) φ z :=
    fun _ hu => of_domain domain_open hu ha (Eventually.of_forall fun n =>
      (h (l n)).differentiableOn.analyticOnNhd domain_open) he
  have hd : deriv φ 0 = 1 := tendsto_nhds_unique
    ((hv _ origin).derivative.limit.eval tendsto_id tendsto_const_nhds)
    (tendsto_const_nhds.congr (fun n => (h (l n)).deriv_zero.symm))
  refine ⟨l,φ,hl,⟨ha.differentiableOn,?_,by simp [φ],hd⟩,hv⟩
  rcases TauCeti.hurwitz_injOn domain_open connected
    (Eventually.of_forall fun n => (h (l n)).differentiableOn) he
    (Frequently.of_forall fun n => (h (l n)).injOn) with hi|⟨v,hv⟩
  · exact hi
  have hh : φ =ᶠ[𝓝 0] fun _ => v := (domain_open.eventually_mem origin).mono fun _ hz => hv _ hz
  rw [hh.deriv_eq,deriv_const'] at hd
  exact False.elim (zero_ne_one hd)

end LeanLibrary.NormalizerLimit
