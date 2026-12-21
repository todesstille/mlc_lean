module

public import LeanLibrary.ComplexDynamics.AccessSide.Result

/-! Contraction for lifts which avoid earlier or forbidden values. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ShrinkingAccess

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

open LeanLibrary.RepellingAccess
variable {G : ℕ → ℂ → ℂ} {c : ℂ}

/-- A limit which hits the closure of the eventually omitted values is constant. -/
theorem collapse (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ n, DifferentiableOn ℂ (G n) U)
    (hb : ∀ n, ∀ z ∈ U, ‖G n z‖ ≤ wall)
    (hx : x ∈ U) (ht : Tendsto (fun n => G n x) atTop (𝓝 c))
    (hm : c ∈ closure {v | ∀ᶠ n in atTop, ∀ z ∈ U, G n z ≠ v}) :
    TendstoLocallyUniformlyOn G (fun _ => c) atTop U := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2 fun K hK hk =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  by_contra hn
  obtain ⟨d,hdi,hb'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have he (n : ℕ) := hd (d n)
  have hu : TauCeti.IsLocallyBoundedOn (fun n => G (d n)) U :=
    TauCeti.isLocallyBoundedOn_def.mpr fun S hs _ => ⟨wall,fun n z hz => hb _ z (hs hz)⟩
  obtain ⟨l,g,hl,hg',hg⟩ := TauCeti.montel ho he hu
  have hx0 : g x = c := tendsto_nhds_unique (hg.tendsto_at hx)
    ((ht.comp hdi.tendsto_atTop).comp hl.tendsto_atTop)
  have hz : ∀ z ∈ U, g z = c := by
    rcases (hg'.analyticOnNhd ho).is_constant_or_isOpen hc with ⟨t,hh⟩ | hop
    · exact fun z h => (hh z h).trans ((hh x hx).symm.trans hx0)
    by_contra hnc
    obtain ⟨_,⟨z,hz,rfl⟩,hv⟩ := mem_closure_iff.mp hm _ (hop U Subset.rfl ho) ⟨x,hx,hx0⟩
    have hh := hl.tendsto_atTop.eventually (hdi.tendsto_atTop.eventually hv)
    exact TauCeti.hurwitz_forall_ne ho hc (Eventually.of_forall (fun n => he (l n))) hg
      hh.frequently (fun h => hnc (fun a ha => (h a ha).trans ((h x hx).symm.trans hx0))) z hz rfl
  have hs := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hg K hK hk
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hs ε hε).exists
  exact hb' (l j) (fun z hv => by simpa only [hz z (hK hv)] using hj z hv)

end LeanLibrary.ShrinkingAccess
