module

public import LeanLibrary.ComplexDynamics.SatelliteSimplicity.NonDividing
public import LeanLibrary.ComplexDynamics.MilnorGeometry.Result

/-!
# Simplicity of the marked quadratic return
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteSimplicity

open Complex Function Filter Set Metric Topology
open scoped ComplexConjugate
open LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap LeanLibrary.OuterCoordinates
open LeanLibrary.DecreasingContinua LeanLibrary.ReturnFilledSet

variable {D : Set ℂ} {g : ℂ → ℂ} {x y : ℂ}

/-! ## The marked quadratic return -/

open LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RayReturn
open LeanLibrary.OrbitCut LeanLibrary.CharacteristicGap LeanLibrary.ClosedReturnMap
open LeanLibrary.QuadraticPreimage LeanLibrary.ConformalPullback LeanLibrary.ProperComponent
open LeanLibrary.TrappedReturn LeanLibrary.ReturnConnectivity LeanLibrary.ReturnIntersection
open LeanLibrary.FullTrappedSet LeanLibrary.FullPreimages LeanLibrary.FiniteBoundary
open LeanLibrary.RepellingDisk LeanLibrary.CriticalPhase LeanLibrary.CriticalRenormalization
open LeanLibrary.SimplePhases LeanLibrary.PhaseCoincidence LeanLibrary.MilnorGeometry
open LeanLibrary.ClosedPullback

variable {c : ℂ} {a b : ℝ} {m : ℕ} {U V : Set ℂ}

theorem point_full (k : ClosedReturn c g x a b m U y) (hc : c ∈ trapped c (m+1) U) :
    FullContinuum ((quadraticMap c) ⁻¹' trapped c (m+1) U) := by
  have ht := quadratic_proper c (trapped_compact c (m+1) U)
  have he : outside c = (filled c)ᶜ := Set.ext fun _ => outside_iff
  have hi : ((quadraticMap c) ⁻¹' trapped c (m+1) U) ⊆ filled c :=
    fun z hz => (filled_iter_iff c z 1).mp hz.1
  have hs : IsConnected ((quadraticMap c) ⁻¹' trapped c (m+1) U)ᶜ := by
    refine complement_connected ht.isClosed (connected_exterior k.gap.landing.left.chart)
      he hi ?_ (fun _ _ => separated_open ht.isClosed)
    intro B ho hb hf
    have hp : IsProperMap (quadraticMap c) := by simpa using iterate_proper c 1
    have hB : quadraticMap c '' B ⊆ filled c := image_inside_filled hb 1
    exact image_subset_iff.mp (enclosed_subset k (quadratic_open c _ ho) hB
      (image_inside_target (quadratic_open c) hp.isClosedMap ho hf))
  refine ⟨ht,connected_quadratic_preimage (trapped_connected k hc).isPreconnected hc,hs,
    zero_on_phase hc, orbitPoint c x m,?_,(orbit_regular k.gap.landing.orbit m).2⟩
  change quadraticMap c (orbitPoint c x m) ∈ trapped c (m+1) U
  rw [return_tip k.gap]
  exact (trapped_cycle k).vertex

theorem point_restriction (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U) :
    Restriction ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D)
      (quadraticMap c ⁻¹' trapped c (m+1) U) := by
  have hc' : c ∈ staysIn ((quadraticMap c)^[m+1]) D := by rwa [t.exactSet]
  have hz : c ∈ D := hc' 0
  have h := rotated_degree (quadratic_first_degree t.buffer.source hz) t.factor
  have hd := full_quadratic_pull t.buffer.source hz
  have hf := (differentiable_quadraticMap c).iterate (m+1)
  have hi := strict_preimage (differentiable_quadraticMap c).continuous t.buffer.strict
  refine ⟨hf,hd.opened,hd.bounded,fun _ hu hv =>
    proper_closure hf.continuous.continuousAt h.target h.proper hu (hi hv), ?_,?_,?_⟩
  · rw [stays_preimage,t.exactSet]
  · intro z
    simp [quadraticMap]
  · intro z hz' w hw' he
    rw [iterate_succ_apply,iterate_succ_apply] at he
    exact (quadratic_fiber c z w).mp (t.factor.bijective.injOn hz' hw' he)

/-- A marked dynamical ray of the original polynomial supplies the invariant
approach outside the critical-point phase of the small filled set. -/
theorem punctured_point_phase (k : ClosedReturn c g x a b m U y)
    (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U) :
    IsConnected ((quadraticMap c ⁻¹' trapped c (m+1) U) \ {orbitPoint c x m}) := by
  have h := point_restriction t hc
  have hp := point_full k hc
  have hu := (orbit_pair k.gap m).left
  have ha := hu.chart.toExternalSeries
  have hx : orbitPoint c x m ∈ quadraticMap c ⁻¹' trapped c (m+1) U := by
    rw [← lift_trapped k]
    exact ⟨x,(trapped_cycle k).vertex,rfl⟩
  have he : (quadraticMap c)^[m+1] (orbitPoint c x m) = orbitPoint c x m := by
    rw [iterate_succ_apply,return_tip k.gap]; rfl
  have hr : squareIter (m+1) (direction (angleAfter m a)) = direction (angleAfter m a) := by
    have hi := k.gap.leftReturn
    rw [angle_power] at hi ⊢
    rw [squareIter,squareIter,← pow_mul,Nat.mul_comm, pow_mul]
    rw [show direction a ^ (2 ^ (m+1) : ℕ) = direction a from hi]
  refine nondividing_of_curve h hp hx (orbit_regular k.gap.landing.orbit m).2 he
    (ray_data ha hu.unit).1 ?_ hu.landing (by positivity : 0 < (2:ℝ)^(m+1))
    (fun _ ht => ray_step ha hu.unit hr ht)
  intro s hs hi
  exact outside_iff.mp (external_maps ha (ray_arg hu.unit hs).1)
    ((filled_iter_iff c _ 1).mp hi.1)

/-- In the critical-value phase the old vertex does not separate the small
filled set. Transfer back by the inverse of the conformal first m steps. -/
theorem punctured_value_phase (k : ClosedReturn c g x a b m U y)
    (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U) :
    IsConnected (trapped c (m+1) U \ {x}) := by
  have hh := punctured_point_phase k t hc
  rw [← lift_trapped k] at hh
  let L := trapped c (m+1) U
  let T := (quadraticMap c)^[m]
  let J := invFunOn T D
  have hi : L ⊆ D := fun z hz => by
    have hs : z ∈ staysIn ((quadraticMap c)^[m+1]) D := by rwa [t.exactSet]
    exact hs 0
  have hl : LeftInvOn J T D := t.factor.bijective.injOn.leftInvOn_invFunOn
  have hx : x ∈ L := (trapped_cycle k).vertex
  have he : J '' (T '' L \ {T x}) = L \ {x} := by
    ext z
    constructor
    · rintro ⟨_,⟨⟨v,hv,rfl⟩,hne⟩,rfl⟩
      rw [hl (hi hv)]
      exact ⟨hv,fun e => hne (mem_singleton_iff.mpr (congrArg T (mem_singleton_iff.mp e)))⟩
    · rintro ⟨hz,hne⟩
      refine ⟨T z,⟨mem_image_of_mem T hz,?_⟩,hl (hi hz)⟩
      exact fun he => hne (mem_singleton_iff.mpr
        (t.factor.bijective.injOn (hi hz) (hi hx) (mem_singleton_iff.mp he)))
  rw [← he]
  exact hh.image J ((conformal_inverse t.factor).continuousOn.mono
    (sdiff_subset.trans ((image_mono hi).trans t.factor.bijective.mapsTo.image_subset)))

/-- The extra alternative in SimplePhases.simple_renormalization follows
from the same hypotheses as the connected repelling return. -/
theorem simple_renormalization (k : ClosedReturn c g x a b m U y)
    (hr : 1 < ‖deriv ((quadraticMap c)^[m+1]) x‖) (hc : c ∈ trapped c (m+1) U) :
    SimplyRenormalizable (m+1) c := by
  obtain ⟨D,V,t,_⟩ := thicken k hr
  exact LeanLibrary.SimplePhases.simple_renormalization k hr hc
    (.inr (punctured_value_phase k t hc))

/-- The original thickening and its critical pullback both have simple
phases. One may keep the full four-ray marking throughout. -/
theorem marked_simplicity (G : Geometry c a b m x y U D V)
    (hc : c ∈ trapped c (m+1) U) :
    let F := (quadraticMap c)^[m+1]
    let K := staysIn F D
    let L := staysIn F (quadraticMap c ⁻¹' D)
    IsConnected (K \ {x}) ∧ IsConnected (L \ {orbitPoint c x m}) ∧
      SimplePhases c K (m+1) ∧ SimplePhases c L (m+1) := by
  have hv := punctured_value_phase G.piece G.thick hc
  have hp := punctured_point_phase G.piece G.thick hc
  have hs := simple_phases (trapped_cycle G.piece) (trapped_connected G.piece hc) (.inr hv)
  dsimp only
  rw [stays_preimage,G.thick.exactSet]
  refine ⟨hv,hp,hs,?_⟩
  rw [← lift_trapped G.piece]
  exact simple_rotate (trapped_onto G.piece) hs

open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.ReturnMembership LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.SatelliteWakeMark LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.TowerCriticalVisits LeanLibrary.MovingReturnBoundary
open LeanLibrary.RationalSatelliteChains

variable {root : ℂ} {period : ℕ → ℕ} {components : ℕ → Set ℂ}
  {θ : ℕ → ℚ} {roots : ℕ → ℂ}

/-- For a non-root member, the parameter test alone suffices. -/
theorem simple_of_mem (h : WakeData a b m root) (ht : c ∈ returnLocus a b m root)
    (hne : c ≠ root) : SimplyRenormalizable (m+1) c := by
  obtain ⟨_,_,_,_,G,_,hk,hq,_,hz,_⟩ := milnor_connected_return h ht hne
  rw [G.thick.exactSet] at hk
  have hs := marked_simplicity G ((connected_iff_critical G.piece).mp hk)
  exact ⟨Nat.succ_pos _,_,_,hq,hz,hs.2.2.2⟩

theorem simple_of_portrait (h : WakeData a b m root) (ht : c ∈ portraitLocus a b m root)
    (hne : c ≠ root) : SimplyRenormalizable (m+1) c :=
  simple_of_mem h ((portrait_locus_eq h) ▸ ht) hne

/-- At each level only its own orbit test is needed on the wake limit. -/
theorem simple_at_level (h : SatelliteChain period components θ roots)
    (S : ∀ i, LevelSector period components θ roots i)
    (hw : c ∈ wakeLimit S) (i : ℕ) (ht : c ∈ levelLocus S i) :
    SimplyRenormalizable (period (i+1)) c := by
  rw [(S i).length]
  exact simple_of_mem (S i).data.wake ht
    (ne_of_mem_of_not_mem (limit_inside h S i hw).2 (root_not_open (S i).data.wake))

/-- Simplicity at every level of a satellite chain passing the critical
orbit tests. No hypothesis on periods of the old vertices is required. -/
theorem tower_simply_renormalizable (h : SatelliteChain period components θ roots)
    (S : ∀ i, LevelSector period components θ roots i)
    (ht : ∀ i, c ∈ levelLocus S i) (i : ℕ) :
    SimplyRenormalizable (period (i+1)) c :=
  simple_at_level h S (all_in_wakes S ht) i (ht i)

/-! ## Satellite contacts in the critical-point phase -/

open LeanLibrary.PolynomialLikeReturn

/-- Rotate the marked contact formula by one phase. Index zero corresponds
to index m in the critical-value phase. -/
theorem critical_contact (G : Geometry c a b m x y U D V)
    {p i j : ℕ} (hp : minimalPeriod (quadraticMap c) x = p)
    (hi : i < m+1) (hj : j < m+1) (hne : i ≠ j) :
    let L := staysIn ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D)
    phase c L i ∩ phase c L j =
      if i % p = j % p then {(quadraticMap c)^[i] (orbitPoint c x m)} else ∅ := by
  let R : ℕ → ℕ := fun k => if k = 0 then m else k-1
  let K := staysIn ((quadraticMap c)^[m+1]) D
  have hx : IsPeriodicPt (quadraticMap c) (m+1) x := G.filled_set.2.2.1.fixed
  have hd : p ∣ m+1 := hp ▸ hx.minimalPeriod_dvd
  have hK : ((quadraticMap c)^[m+1]) '' K = K := by
    unfold K
    rw [G.thick.exactSet]
    exact trapped_onto G.piece
  have rot : ∀ k < m+1, R k < m+1 ∧ Nat.ModEq p (R k + 1) k ∧
      phase c (phase c K m) k = phase c K (R k) ∧
      (quadraticMap c)^[k] (orbitPoint c x m) = (quadraticMap c)^[R k] x := by
    rintro (_|k) hk
    · exact ⟨Nat.lt_succ_self m, hd.modEq_zero_nat, by simp [phase,R], rfl⟩
    · have he : R (k+1) = k := by simp [R]
      rw [he]
      refine ⟨by omega, Nat.ModEq.rfl, rotated_phase hK k, ?_⟩
      rw [iterate_succ_apply,return_tip G.piece.gap]
  obtain ⟨hi',hpi,hei,hxi⟩ := rot i hi
  obtain ⟨hj',hpj,hej,_⟩ := rot j hj
  have hn : R i ≠ R j := by unfold R; split_ifs <;> omega
  have hm : R i % p = R j % p ↔ i % p = j % p :=
    ⟨fun h => hpi.symm.trans (((show Nat.ModEq p (R i) (R j) from h).add_right 1).trans hpj),
     fun h => Nat.ModEq.add_right_cancel' 1 (hpi.trans (Nat.ModEq.trans h hpj.symm))⟩
  have hl : staysIn ((quadraticMap c)^[m+1]) (quadraticMap c ⁻¹' D) = phase c K m := by
    unfold K phase
    rw [stays_preimage,G.thick.exactSet,lift_trapped G.piece]
  dsimp only
  rw [hl,hei,hej,hxi]
  have h := G.phase_contact hp hi' hj' hn
  dsimp only at h
  simp only [hm] at h
  exact h

/-- A non-root member of a single level locus has a simple restriction
with the satellite contact pattern. In particular phases zero and p meet,
where p is the parent period and the return has period strictly above p. -/
theorem satellite_at_level (h : SatelliteChain period components θ roots)
    (S : ∀ i, LevelSector period components θ roots i) (i : ℕ)
    (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    let p := period i
    let n := period (i+1)
    let F := (quadraticMap c)^[n]
    let z := orbitPoint c ((S i).f c) (S i).m
    0 < p ∧ p < n ∧ ∃ D V, QuadraticLike F D V ∧
      let L := staysIn F D
      (0 : ℂ) ∈ L ∧ IsConnected L ∧ IsConnected (L \ {z}) ∧ SimplePhases c L n ∧
        ∀ j k : ℕ, j < n → k < n → j ≠ k →
          phase c L j ∩ phase c L k =
            if j % p = k % p then {(quadraticMap c)^[j] z} else ∅ := by
  have hw := (S i).data.wake
  obtain ⟨_,_,D,V,G,_,hk,hq,hl,hz,_⟩ := milnor_connected_return hw ht hne
  have ho := (return_locus_compact hw).2.1 ht
  rw [wake_formula hw] at ho
  have hc := (ho.resolve_left hne).2
  have he := (S i).data.branch.label hc
  have hp := (S i).data.branch.exactPeriod c (Or.inr hc)
  rw [← he] at G
  rw [G.thick.exactSet] at hk
  obtain ⟨_,htip,_,hs⟩ := marked_simplicity G ((connected_iff_critical G.piece).mp hk)
  refine ⟨all_positive h i, all_strict h (all_positive h) (Nat.lt_succ_self i), ?_⟩
  dsimp only
  rw [(S i).length]
  exact ⟨_,_,hq,hz,hl,htip,hs, fun _ _ hj hk hne => critical_contact G hp hj hk hne⟩

end LeanLibrary.SatelliteSimplicity
