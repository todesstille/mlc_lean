module

public import LeanLibrary.ComplexDynamics.BaseLimit.Rotate

public import LeanLibrary.ComplexDynamics.PetalExtension.Result

/-! Subsequence selection over the full analytic class, including the exceptional quadratic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BaseLimit

open LeanLibrary.NormalizerLimit LeanLibrary.PetalExtension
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

def base (φ : ℂ → ℂ) := model ∘ invFunOn φ domainV

theorem base_rep (h : IsNormalizer φ) : Represents (base φ) φ :=
  ⟨h,fun _ hz => congrArg model (h.injOn.leftInvOn_invFunOn hz)⟩

theorem source_change (h : IsNormalizer φ) (hc : ∀ z ∈ domainV, Moves F φ z)
    (hx : x ∈ φ '' domainV) :
    Moves (fun n => F n ∘ invFunOn φ domainV) id x := by
  obtain ⟨z,hz,rfl⟩ := hx
  let g := invFunOn φ domainV
  have he : g ∘ φ =ᶠ[𝓝 z] id :=
    (domain_open.eventually_mem hz).mono (fun _ hw => h.injOn.leftInvOn_invFunOn hw)
  obtain ⟨ha,hd⟩ := normal_regular h domain_open hz
  have hh : AnalyticAt ℂ g (φ z) :=
    (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp (analyticAt_id.congr he.symm)
  have ht : Moves F φ (g (φ z)) := by
    rw [show g (φ z) = z from he.self_of_nhds]
    exact hc _ hz
  refine (ht.comp (stationary hh)).source ?_
  filter_upwards [(normal_open h).eventually_mem (mem_image_of_mem φ hz)] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact (congrArg φ (h.injOn.leftInvOn_invFunOn hw)).symm

theorem subsequence (ha : Tendsto α atTop (𝓝 0)) (hb : ∀ n, Based (h n) (T n)) :
    ∃ (l : ℕ → ℕ) (f : ℂ → ℂ) (S : Set ℂ) (M : ℕ → ℂ → ℂ), StrictMono l ∧ Based f S ∧
      Family f S criticalValue (fun n => twist (h (l n)) (turn (α (l n)))) M
        (fun n => source (T (l n)) (α (l n))) := by
  by_cases hq : ∃ᶠ n in atTop, h n = Qzero ∧ T n = univ
  · obtain ⟨l,hl,h'⟩ := extraction_of_frequently_atTop hq
    have hc : Based Qzero univ := Or.inl ⟨rfl,rfl⟩
    refine ⟨l,_,_,_,hl,hc,rotate (ha.comp hl.tendsto_atTop) hc
      (M := fun _ => id) (fun _ _ => stationary analyticAt_id) ?_⟩
    intro n z _
    rw [(h' n).1,(h' n).2]
    exact ⟨mem_univ _,rfl⟩
  have hm : ∀ᶠ n in atTop, ∃ φ, Represents (h n) φ ∧ T n = φ '' domainV :=
    (not_frequently.mp hq).mono fun n hn => (hb n).resolve_left hn
  obtain ⟨u,hu,hh⟩ := extraction_of_frequently_atTop hm.frequently
  choose Φ hΦ hT using hh
  obtain ⟨v,φ,hv,hφ,ht⟩ := normalizers (F := Φ) (fun n => (hΦ n).normal)
  have hc : Based (base φ) (φ '' domainV) := Or.inr ⟨φ,base_rep hφ,rfl⟩
  refine ⟨u ∘ v,_,_,_,hu.comp hv,hc,rotate (ha.comp (hu.comp hv).tendsto_atTop)
    hc (fun _ hz => source_change hφ ht hz) ?_⟩
  rintro n _ ⟨z,hz,rfl⟩
  simp only [comp_apply,hT,base,hφ.injOn.leftInvOn_invFunOn hz]
  exact ⟨mem_image_of_mem _ hz,(hΦ _).equation hz⟩

end LeanLibrary.BaseLimit
