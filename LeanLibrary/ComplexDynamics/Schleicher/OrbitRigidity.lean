module

public import LeanLibrary.ComplexDynamics.Schleicher.OrbitContinuum

/-! Collapse of the orbit continuum implies parameter rigidity at a repelling return. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.GreenContinuity LeanLibrary.Tuning.Root LeanLibrary.Tuning.CriticalRay
open LeanLibrary.MilnorUniformization LeanLibrary.BoundaryExtension

variable {U : Set ℂ} {c : ℂ} {C : Set ℂ} {i : ℕ} {k : ℕ}

private theorem graph_maps :
    MapsTo (fun p : ℂ × ℂ => (p.1,(quadraticMap p.1)^[k] p.2))
      (returnGraph c C i k U) (returnGraph c C i k U) := by
  apply MapsTo.closure _ (continuous_fst.prodMk (orbit_joint _))
  intro p hp
  obtain ⟨n,d,hd,rfl⟩ := mem_iUnion.mp hp
  refine mem_iUnion.mpr ⟨n+1,d,hd,?_⟩
  dsimp only
  rw [← iterate_add_apply,Nat.mul_succ,← add_assoc,add_comm k (i+k*n)]

/-- A maximum of the displacement of two consecutive returns cannot
be positive on a compact forward invariant set of expanding secants. -/
private theorem graph_repeats (hi : C ⊆ mandelbrotSet) (hc : c ∈ C)
    (hp : IsPeriodicPt (quadraticMap c) k ((quadraticMap c)^[i] c))
    (hr : 1 < ‖deriv ((quadraticMap c)^[k]) ((quadraticMap c)^[i] c)‖)
    (hs : orbitContinuum c C i k ⊆ {(quadraticMap c)^[i] c}) :
    ∃ U ∈ 𝓝 c, ∀ d ∈ patch C c U,
      (quadraticMap d)^[i] d = (quadraticMap d)^[i+k] d := by
  obtain ⟨D,hD,he,hd⟩ := joint_secant k
  let f (z : ℂ × ℂ) := (quadraticMap z.1)^[k] z.2
  let g (z : ℂ × ℂ) := D (z.1,z.2,f z)
  have hg : Continuous g := hD.comp (continuous_fst.prodMk (continuous_snd.prodMk (orbit_joint k)))
  have ht : limitGraph c C i k ⊆ {z | 1 < ‖g z‖} := by
    rintro ⟨a,b⟩ hz
    obtain rfl : a = c := graph_first hz
    obtain rfl : b = (quadraticMap a)^[i] a := hs ⟨_,hz,rfl⟩
    change 1 < ‖D (a,(quadraticMap a)^[i] a,(quadraticMap a)^[k] ((quadraticMap a)^[i] a))‖
    rw [hp.eq,hd]
    exact hr
  obtain ⟨U,hu,hU⟩ := graph_shrink hi (isOpen_lt continuous_const hg.norm) ht
  have hh : IsCompact (returnGraph c C i k U) :=
    (isCompact_mandelbrotSet.prod (isCompact_closedBall (0:ℂ) 2)).of_isClosed_subset
      isClosed_closure (graph_bound hi)
  have hm := mem_iInter₂.mp (graph_center (i := i) (k := k) hc) U hu
  obtain ⟨z,hz,hmax⟩ := hh.exists_isMaxOn ⟨_,hm⟩
    (show ContinuousOn (fun p => ‖p.2 - f p‖) _ from (continuous_snd.sub (orbit_joint k)).norm.continuousOn)
  have hh' : ‖z.2 - f z‖ ≤ 0 := by
    by_contra! hpos
    have hl := hmax (graph_maps hz)
    change ‖f z - (quadraticMap z.1)^[k] (f z)‖ ≤ ‖z.2 - f z‖ at hl
    have he' : f z - (quadraticMap z.1)^[k] (f z) = (z.2 - f z) * g z := he z.1 z.2 (f z)
    rw [he',norm_mul] at hl
    exact (lt_mul_of_one_lt_right hpos (show 1 < ‖g z‖ from hU hz)).not_ge hl
  refine ⟨U,hu,fun d ht => ?_⟩
  have ha := hmax (graph_member (i := i) (k := k) ht 0)
  have he'' := sub_eq_zero.mp (norm_le_zero_iff.mp (ha.trans hh'))
  simpa only [f,Nat.mul_zero,add_zero,← iterate_add_apply,add_comm k i] using he''

theorem orbit_rigidity (hi : C ⊆ mandelbrotSet) (hc : c ∈ C)
    (ht : IsConnected C) (hK : IsCompact C) (hk : 0 < k)
    (hp : IsPeriodicPt (quadraticMap c) k ((quadraticMap c)^[i] c))
    (hr : 1 < ‖deriv ((quadraticMap c)^[k]) ((quadraticMap c)^[i] c)‖)
    (hs : orbitContinuum c C i k ⊆ {(quadraticMap c)^[i] c}) : C = {c} := by
  obtain ⟨U,hu,hU⟩ := graph_repeats hi hc hp hr hs
  have hm : c ∈ patch C c U := mem_connectedComponentIn ⟨hc,mem_of_mem_nhds hu⟩
  obtain ⟨_,_,he⟩ := (show IsPreconnected (patch C c U) from isPreconnected_connectedComponentIn
    ).eqOn_const_of_mapsTo (critical_finite (show i < i+k by omega)).isDiscrete
      continuousOn_id (fun _ hz => hU _ hz) ⟨_,hU _ hm⟩
  exact patch_rigidity hc hK ht.2 hu (fun _ hz => (he hz).trans (he hm).symm)

end LeanLibrary.Schleicher
