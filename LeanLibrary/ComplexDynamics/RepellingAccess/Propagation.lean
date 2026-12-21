module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Uniform

/-! RepellingAccess — Propagation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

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

variable {G : ℕ → ℂ → ℂ}

/-- One backward orbit tending to the parabolic puncture is enough. There is
no hypothesis on the topology or the boundedness of the continuation domain. -/
theorem propagate (ho : IsOpen U) (hc : IsPreconnected U)
    (hd : ∀ n, DifferentiableOn ℂ (G n) U)
    (hm : ∀ n, MapsTo (G n) U (turn '' region))
    (hx : x ∈ U) (ht : Tendsto (fun n => G n x) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn G (fun _ => 0) atTop U := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).2 fun K hK hk =>
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  by_contra hb
  have ha := ht.eventually (ball_mem_nhds _ one_pos)
  obtain ⟨d,hdi,hb'⟩ := extraction_of_frequently_atTop ((not_eventually.mp hb).and_eventually ha)
  have he (n : ℕ) := hd (d n)
  have hu : TauCeti.IsLocallyBoundedOn (fun n => G (d n)) U := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun S hs _ => ⟨wall,fun n z hz => ?_⟩
    exact (inside hc (he n).continuousOn hx (mem_ball_zero_iff.mp (hb' n).2)
      (fun _ h => Or.inr (hm _ h)) z (hs hz)).le
  obtain ⟨l,g,hl,_,hg⟩ := TauCeti.montel ho he hu
  have hn : ∀ n, ∀ z ∈ U, G (d (l n)) z ≠ 0 := by
    intro n z hz
    obtain ⟨t,_,ht'⟩ := hm (d (l n)) hz
    rw [← ht']
    exact exp_ne_zero _
  have hx0 : g x = 0 := tendsto_nhds_unique (hg.tendsto_at hx)
    ((ht.comp hdi.tendsto_atTop).comp hl.tendsto_atTop)
  have hz := (TauCeti.hurwitz ho hc (Eventually.of_forall (fun n => he (l n))) hg
    (Eventually.of_forall hn).frequently).resolve_left (fun h => h x hx hx0)
  have hs := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hg K hK hk
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hs ε hε).exists
  exact (hb' (l j)).1 (fun z hv => by simpa only [hz z (hK hv)] using hj z hv)

end LeanLibrary.RepellingAccess
