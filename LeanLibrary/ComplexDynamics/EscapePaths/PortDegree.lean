module

public import LeanLibrary.ComplexDynamics.EscapePaths.ParentDegree

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}


theorem Port.degree_planar (h : Port F D Y U L s c A₀ X)
    (hs : Planar F D) (ht : ∀ a ∈ D, Two F a)
    (hd : recorded F D Y U L s c v p) : Two X v := by
  obtain ⟨w,hw,z,hz,k,hv,hk,rfl⟩ := hd
  have hs' : s*s = 1 := by rcases h.sign with rfl|rfl <;> simp
  have sn : s ≠ 0 := by rcases h.sign with rfl|rfl <;> simp
  obtain ⟨A,ha,he,ht'⟩ := signed_section hs' hv
  obtain ⟨h₁,h₂⟩ := hk.stable hs.op hs.hol
  have hy : AnalyticAt ℂ (Y ∘ A) v := (h.charts.outgoing _ hw).comp_of_eq ha he
  have h₃ : IsOpen (outlet L) := isOpen_lt continuous_re continuous_const
  have hw' : ∀ᶠ x in 𝓝 v, A x ∈ outlet L :=
    ha.continuousAt.eventually (h₃.eventually_mem (he.symm ▸ hw))
  have htY : Two (F^[k]) ((Y ∘ A) v) := by
    rw [comp_apply,he]
    exact hk.two_planar hs (h.charts.omits _ hz) h.charts.distinct ht
  let T := F^[k] ∘ Y ∘ A
  have hT : Two T v := htY.pre hy.continuousAt (by
    refine ⟨_,inter_mem hw' ht',?_⟩
    intro x hx y hy he'
    exact hx.2.trans ((congrArg (fun u => target (s*u+c))
      (h.charts.univalent hx.1 hy.1 he')).trans hy.2.symm))
  have heq : T v = U z := by simp [T,he,hk.value]
  have haT : AnalyticAt ℂ T v := h₁.comp_of_eq hy (by simp [he])
  have hZ := h.charts.incoming z hz
  have hd := (exists_injOn_nhds_iff_deriv_ne_zero hZ).mp
    ⟨inlet,inlet_open.mem_nhds hz,h.charts.inj⟩
  let B := hZ.hasStrictDerivAt.localInverse _ _ _ hd
  have hl : ∀ᶠ t in 𝓝 z, B (U t) = t := hZ.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ y in 𝓝 (U z), U (B y) = y := hZ.hasStrictDerivAt.eventually_right_inverse hd
  have hb : AnalyticAt ℂ B (U z) := hZ.analyticAt_localInverse hd
  let P (x : ℂ) := target (s*B x)
  obtain ⟨W,hW,hI⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
    (target_analytic (s*z))).mpr (target_derivative _)
  have hc : Tendsto (fun x => s*B x) (𝓝 (U z)) (𝓝 (s*z)) := by
    simpa only [hl.self_of_nhds] using hb.continuousAt.tendsto.const_mul s
  have hP : ∃ V ∈ 𝓝 (T v), InjOn P V := by
    rw [heq]
    refine ⟨_,inter_mem hr (hc hW),?_⟩
    intro x hx y hy he'
    exact hx.1.symm.trans ((congrArg U
      (mul_left_cancel₀ sn (hI hx.2 hy.2 he'))).trans hy.1)
  apply (hT.post haT.continuousAt hP).congr
  have hlim : Tendsto T (𝓝 v) (𝓝 (U z)) := heq ▸ haT.continuousAt.tendsto
  have hlim' : Tendsto (Y ∘ A) (𝓝 v) (𝓝 (Y w)) := by
    simpa only [comp_apply,he] using hy.continuousAt.tendsto
  have hlim'' : Tendsto (B ∘ T) (𝓝 v) (𝓝 z) := by
    simpa only [hl.self_of_nhds] using hb.continuousAt.tendsto.comp hlim
  filter_upwards [ht',hw',hlim'.eventually h₂,hlim.eventually hr,
    hlim''.eventually (inlet_open.eventually_mem hz)] with x hx hwx hF hr' hzb
  exact h.value _ _ ⟨A x,hwx,B (T x),hzb,k,hx,⟨hF.inside,hr'.symm⟩,rfl⟩

theorem Port.degree (h : Port F D Y U L s c A₀ X)
    (hs : Sheet F D) (ht : ∀ a ∈ D, Two F a)
    (hd : recorded F D Y U L s c v p) : Two X v :=
  Port.degree_planar h hs.planar ht hd

end LeanLibrary.EscapePaths
