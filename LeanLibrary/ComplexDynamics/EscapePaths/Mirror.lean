module

public import LeanLibrary.ComplexDynamics.EscapePaths.CriticalDisk

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

def flip (D : Set ℂ) : Set ℂ := conj ⁻¹' D

theorem flip_hol (h : AnalyticOnNhd ℂ F D) (o : IsOpen D) :
    AnalyticOnNhd ℂ (mirror F) (flip D) := by
  apply DifferentiableOn.analyticOnNhd _ (o.preimage continuous_conj)
  intro z hz
  have hh := reflected_derivative (h (conj z) hz).differentiableAt.hasDerivAt
  rw [conj_conj] at hh
  exact hh.differentiableAt.differentiableWithinAt

theorem regular_conj (h : u ∈ regular_values) : conj u ∈ regular_values := by
  constructor
  · simpa using h.1
  · intro he
    exact h.2 (by simpa using congrArg (fun z : ℂ => conj z) he)

theorem Sheet.free (s : Sheet F D) (hu : u ∈ D) (hh : F u ∈ regular_values) :
    deriv F u ≠ 0 := by
  have he : D.indicator F u ∈ regular_values := by rw [indicator_of_mem hu]; exact hh
  obtain ⟨e,hs,hf⟩ := s.cover.isLocalHomeomorphOn _ he
  refine (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (s.hol u hu)).mp
    ⟨e.source ∩ D,inter_mem (e.open_source.mem_nhds hs) (s.op.mem_nhds hu),?_⟩
  intro x hx y hy h
  apply e.injOn hx.1 hy.1
  rw [← hf,indicator_of_mem hx.2,indicator_of_mem hy.2,h]

theorem Sheet.reflected (s : Sheet F D) : Sheet (mirror F) (flip D) := by
  have ho : IsOpen (flip D) := s.op.preimage continuous_conj
  have ha := flip_hol s.hol s.op
  refine ⟨ho,?_,by simpa [flip] using s.inside,by simp [mirror,s.fixed],ha,?_⟩
  · obtain ⟨M,hM⟩ := s.bd.exists_norm_le
    exact (isBounded_closedBall (x := (0:ℂ)) (r := M)).subset fun z hz =>
      mem_closedBall_zero_iff.mpr (by simpa using hM (conj z) hz)
  apply partial_cover ho values_open (fun h => h.1 rfl) ha
  · intro u hu hh
    have hn : F (conj u) ∈ regular_values := by simpa [mirror] using regular_conj hh
    have hd := reflected_derivative (s.hol _ hu).differentiableAt.hasDerivAt
    change HasDerivAt _ _ (conj (conj u)) at hd
    rw [conj_conj] at hd
    rw [hd.deriv]
    simpa using s.free (u := conj u) hu hn
  · intro U hU hC hs x hx hu
    have hC' : Convex ℝ (flip U) := hC.linear_preimage conjCLE.toLinearMap
    have hm : flip U ⊆ regular_values := fun z hz => by
      simpa using regular_conj (hs (show conj z ∈ U from hz))
    have hh : F (conj x) ∈ flip U := hu
    have he : D.indicator F (conj x) = id (F (conj x)) := indicator_of_mem (show conj x ∈ D from hx) F
    have ho' : IsOpen (flip U) := hU.preimage continuous_conj
    obtain ⟨g,hg,h0,hd,hf⟩ := lift_convex ho' hC' s.cover s.cover_analytic analyticOnNhd_id
      (fun _ hz => hm hz) hh he
    have hg' := flip_hol hg ho'
    rw [show flip (flip U) = U by ext z; simp [flip]] at hg'
    refine ⟨mirror g,hg',by simp [mirror,h0],?_,?_⟩
    · intro z hz
      have hh := s.on_cover (hd (show conj z ∈ flip U by simpa [flip] using hz))
      simpa [flip,mirror] using hh
    · intro z hz
      have hh : conj z ∈ flip U := by simpa [flip] using hz
      have hh' := hf _ hh
      rw [indicator_of_mem (s.on_cover (hd hh))] at hh'
      simp [mirror,hh']

theorem NoPuncture.reflected (h : NoPuncture D) : NoPuncture (flip D) :=
  by
    intro z hz
    apply h (conj z)
    have ht := conj_punctured (conj z)
    rw [conj_conj] at ht
    filter_upwards [ht.eventually_mem hz] with u hu
    simpa [flip] using hu

end LeanLibrary.EscapePaths
