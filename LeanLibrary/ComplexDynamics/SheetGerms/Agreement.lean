module

public import LeanLibrary.ComplexDynamics.SheetGerms.Test

/-! SheetGerms — Agreement. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

theorem unique_near (g : Target c U Y) (hx : x ∈ U)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hz : Hits c p M V z m (Y x)) :
    ∃ W ∈ 𝓝 z, ∀ v ∈ W, ∀ w ∈ W, ∀ t,
      Hits c p M V v m t → Hits c p M V w m t → v = w := by
  obtain ⟨r,hr⟩ := finite_test hv hm
  obtain ⟨n,hn,hh,hc,A,hA,hi⟩ := (Filter.Eventually.and hz
    ((retreat_more (log_positive hm hv.expands) z r).and
    (representative_regular hv hm z))).exists
  obtain ⟨L,hL,hz'⟩ := g.pullback hx hn
  have hd := hL.regular g hx
  rw [hz'] at hd
  obtain ⟨S,hs,hj⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (((differentiable_quadraticMap c).iterate (m+n*p)).analyticAt _)).mpr hd
  have ht : ContinuousAt (fun z : ℂ => (z-n*M).re) z := by fun_prop
  refine ⟨_,inter_mem hA (inter_mem (hc.preimage_mem_nhds hs)
    (ht.preimage_mem_nhds (Iio_mem_nhds hh))),?_⟩
  intro v hv' w hw' t h₁ h₂
  exact hi hv'.1 hw'.1 (hj hv'.2.1 hw'.2.1 (((hr m n v t hv'.2.2).mp h₁).trans
    ((hr m n w t hw'.2.2).mp h₂).symm))

theorem agree (g : Target c U Y) {K : Set ℂ} (hs : K ⊆ U) (hk : IsPreconnected K)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hb : ContinuousOn B K) (hd : ContinuousOn D K)
    (h : ∀ w ∈ K, Hits c p M V (B w) m (Y w))
    (h' : ∀ w ∈ K, Hits c p M V (D w) m (Y w))
    (hx : x ∈ K) (he : B x = D x) :
    EqOn B D K := by
  have hl : ∀ w ∈ K, ∀ᶠ v in 𝓝[K] w, (B w = D w ↔ B v = D v) := by
    intro w hw
    by_cases hw' : B w = D w
    · obtain ⟨W,hW,hi⟩ := unique_near g (hs hw) hv hm (h w hw)
      have hd' := hd w hw
      filter_upwards [self_mem_nhdsWithin,(hb w hw).preimage_mem_nhdsWithin hW,
        hd'.preimage_mem_nhdsWithin (show W ∈ 𝓝 (D w) by rwa [← hw'])] with v hv' h₁ h₂
      exact iff_of_true hw' (hi _ h₁ _ h₂ _ (h v hv') (h' v hv'))
    · have ht := ((hb w hw).sub (hd w hw)).eventually_ne (sub_ne_zero.mpr hw')
      exact ht.mono fun v he' => iff_of_false hw' (sub_ne_zero.mp he')
  exact fun v hv' => (hk.induction₂ (fun w v => (B w = D w ↔ B v = D v)) hl
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hv').mp he

end LeanLibrary.SheetGerms
