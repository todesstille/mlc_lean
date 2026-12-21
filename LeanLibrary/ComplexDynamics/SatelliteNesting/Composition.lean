module

public import LeanLibrary.ComplexDynamics.SatelliteNesting.Local
public import LeanLibrary.ComplexDynamics.SatelliteNesting.Restriction

/-!
# Composition on the marked dynamical planes
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.ClosedWake LeanLibrary.CriticalPhase LeanLibrary.CriticalRenormalization
open LeanLibrary.ExteriorLogarithm LeanLibrary.HyperbolicComponents LeanLibrary.MarkedStraightening
open LeanLibrary.MilnorGeometry LeanLibrary.OrbitCut LeanLibrary.PhaseCoincidence
open LeanLibrary.PolynomialLikeReturn LeanLibrary.QuadraticPreimage LeanLibrary.ReturnFilledSet
open LeanLibrary.ReturnIntersection LeanLibrary.ReturnLocus LeanLibrary.SatelliteSimplicity
open LeanLibrary.SatelliteTower LeanLibrary.SatelliteWakeMark LeanLibrary.SimplePhases
open LeanLibrary.TowerCriticalVisits LeanLibrary.TrappedReturn

variable {c x y d : ℂ} {n q : ℕ} {U D V K : Set ℂ} {φ : ℂ ≃ₜ ℂ}
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
variable {i : ℕ}

variable {S : ∀ i, LevelSector p H θ roots i} {j : ℕ}

/-- The critical-point phase specified by the two marked angles.
All choices of thickening give the same set. -/
def little (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) (c : ℂ) : Set ℂ :=
  {z | ∃ y U D V, Geometry c (S i).a (S i).b (S i).m ((S i).f c) y U D V ∧
    z ∈ quadraticMap c ⁻¹' trapped c ((S i).m+1) U}

theorem little_eq (G : Geometry c (S i).a (S i).b (S i).m ((S i).f c) y U D V) :
    little S i c = quadraticMap c ⁻¹' trapped c ((S i).m+1) U := by
  refine Subset.antisymm ?_ (fun _ hz => ⟨_,_,_,_,G,hz⟩)
  rintro z ⟨_,_,_,_,H,hz⟩
  rwa [(G.unique_piece H.marked).2.2]

theorem little_data (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    minimalPeriod (quadraticMap c) ((S i).f c) = p i ∧
    ∃ y U D V, Geometry c (S i).a (S i).b (S i).m ((S i).f c) y U D V ∧
      c ∈ trapped c ((S i).m+1) U := by
  have hw := (S i).data.wake
  have hd := (return_locus_compact hw).2.1 ht
  rw [wake_formula hw] at hd
  obtain ⟨hm,ho⟩ := hd.resolve_left hne
  obtain ⟨y,U,D,V,G⟩ := milnor_geometry hw hm ho
  rw [← (S i).data.branch.label ho] at G
  exact ⟨(S i).data.branch.exactPeriod c (Or.inr ho),_,_,_,_,G,(G.tests hw ho).1.mp ht⟩

theorem little_properties (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    let F := (quadraticMap c)^[p (i+1)]
    let L := little S i c
    let x := orbitPoint c ((S i).f c) (S i).m
    (∃ B W, QuadraticLike F B W ∧ staysIn F B = L) ∧ MapsTo F L L ∧
      (0 : ℂ) ∈ L ∧ IsConnected L ∧ x ∈ L ∧ IsConnected (L \ {x}) ∧ SimplePhases c L (p (i+1)) ∧
      ∀ a b : ℕ, a < p (i+1) → b < p (i+1) → a ≠ b →
        phase c L a ∩ phase c L b =
          if a % p i = b % p i then {((quadraticMap c)^[a]) x} else ∅ := by
  obtain ⟨hp,_,U,D,_,G,hc⟩ := little_data ht hne
  obtain ⟨hq,hz,_⟩ := G.critical_phase hc
  have he : staysIn ((quadraticMap c)^[(S i).m+1]) (quadraticMap c ⁻¹' D) = little S i c := by
    rw [stays_preimage,G.thick.exactSet,little_eq G]
  obtain ⟨_,hv,_,hs⟩ := marked_simplicity G hc
  dsimp only
  rw [(S i).length,← he]
  refine ⟨⟨_,_,hq,rfl⟩,fun _ hz => stays_shift hz 1,hz,?_,?_,hv,hs,
    fun _ _ ha hb hn => critical_contact G hp ha hb hn⟩
  · rw [he,little_eq G]
    exact connected_quadratic_preimage (trapped_connected G.piece hc).isPreconnected hc
  · rw [he,little_eq G,← LeanLibrary.ReturnConnectivity.lift_trapped G.piece]
    exact ⟨_,(trapped_cycle G.piece).vertex,rfl⟩

theorem little_step (h : SatelliteChain p H θ roots)
    (ht : c ∈ levelLocus S (i+1)) (hne : c ≠ roots (i+1)) :
    little S (i+1) c ⊆ little S i c := by
  have hd := (return_locus_compact (S (i+1)).data.wake).2.1 ht
  have hm := deeper_body h S (Nat.lt_succ_self i) hd
  obtain ⟨_,_,_,_,G⟩ := milnor_geometry (S i).data.wake hm.1 hm.2
  rw [← (S i).data.branch.label hm.2] at G
  obtain ⟨_,_,_,_,_,G',hc⟩ := little_data ht hne
  have he := dynamical_nesting h S hd G G' hc 0
  rw [iterate_zero,image_id,(S i).length,(S (i+1)).length] at he
  rw [little_eq G',little_eq G]
  exact preimage_mono (he.trans inter_subset_right)

theorem earlier_level (h : SatelliteChain p H θ roots)
    (ht : c ∈ levelLocus S j) (hij : i < j) : c ∈ levelLocus S i ∧ c ≠ roots i := by
  have hd := (return_locus_compact (S j).data.wake).2.1 ht
  have hm := deeper_body h S hij hd
  refine ⟨level_nesting h S hij.le ht,?_⟩
  intro he
  subst c
  exact root_not_open (S i).data.wake hm.2

theorem little_nesting (h : SatelliteChain p H θ roots)
    (ht : c ∈ levelLocus S j) (hne : c ≠ roots j) (hij : i ≤ j) :
    little S j c ⊆ little S i c := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    obtain ⟨he,hk⟩ := earlier_level h ht (Nat.lt_succ_self k)
    exact (little_step h ht hne).trans (ih he hk)

theorem divides (h : SatelliteChain p H θ roots) (hij : i ≤ j) : p i ∣ p j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih => rw [h.periods k]; exact dvd_mul_of_dvd_left ih _

theorem divided_period
    (hs : Straightens ((quadraticMap c)^[n]) K d φ)
    (hi : MapsTo ((quadraticMap c)^[n]) K K) (hn : 0 < n) (hx : x ∈ K)
    (hz : minimalPeriod (quadraticMap c) x = q) (hd : n ∣ q) :
    minimalPeriod (quadraticMap d) (φ x) = q / n := by
  calc
    _ = minimalPeriod ((quadraticMap c)^[n]) x := by
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro l
      obtain ⟨_,_,hd,hh⟩ := conjugate_power hs ((differentiable_quadraticMap c).iterate _).continuous hi l
      change (quadraticMap d)^[l] (φ x) = φ x ↔ _
      rw [← hh x (hd hx),φ.injective.eq_iff]
      rfl
    _ = _ := by
      rw [minimalPeriod_iterate_eq_div_gcd hn.ne',hz,
        Nat.gcd_eq_right hd]

theorem marked_period (h : SatelliteChain p H θ roots) (ht : c ∈ levelLocus S j)
    (hne : c ≠ roots j) (hij : i < j)
    (hs : Straightens ((quadraticMap c)^[p (i+1)]) (little S i c) d φ) :
    minimalPeriod (quadraticMap d) (φ (orbitPoint c ((S j).f c) (S j).m)) = p j / p (i+1) := by
  let z := orbitPoint c ((S j).f c) (S j).m
  have hp := (little_data ht hne).1
  have hz : minimalPeriod (quadraticMap c) z = p j := by
    have hm : (S j).f c ∈ periodicPts (quadraticMap c) := by
      rw [← not_not (a := _ ∈ periodicPts _),← minimalPeriod_eq_zero_iff_notMem_periodicPts,hp]
      exact (all_positive h j).ne'
    exact (minimalPeriod_apply_iterate hm (S j).m).trans hp
  obtain ⟨hl,he⟩ := earlier_level h ht hij
  have hi := (little_properties hl he).2.1
  have hx : z ∈ little S i c := little_nesting h ht hne hij.le
    (little_properties ht hne).2.2.2.2.1
  exact divided_period hs hi (all_positive h _) hx hz (divides h hij)

/-- A deeper satellite return on a straightened plane is genuinely
quadratic-like, with precisely the marked contacts at the divided periods.
The input straightens the earlier level alone. -/
theorem relative_return (h : SatelliteChain p H θ roots)
    (ht : c ∈ levelLocus S j) (hne : c ≠ roots j) (hij : i < j)
    (hs : Straightens ((quadraticMap c)^[p (i+1)]) (little S i c) d φ) :
    let r := p j / p (i+1)
    let q := p (j+1) / p (i+1)
    let L := φ '' little S j c
    let x := φ (orbitPoint c ((S j).f c) (S j).m)
    0 < r ∧ r < q ∧ minimalPeriod (quadraticMap d) x = r ∧
      (∃ B W, QuadraticLike ((quadraticMap d)^[q]) B W ∧ staysIn ((quadraticMap d)^[q]) B = L) ∧
      (0 : ℂ) ∈ L ∧ IsConnected L ∧ x ∈ L ∧ IsConnected (L \ {x}) ∧ SimplePhases d L q ∧
      ∀ a b : ℕ, a < q → b < q → a ≠ b →
        phase d L a ∩ phase d L b =
          if a % r = b % r then {(quadraticMap d)^[a] x} else ∅ := by
  have hn := all_positive h (i+1)
  have hr := Nat.mul_div_cancel' (divides h hij)
  have hq := Nat.mul_div_cancel' (divides h (Nat.succ_le_succ hij.le))
  have hl := little_nesting h ht hne hij.le
  obtain ⟨ht',he⟩ := earlier_level h ht hij
  obtain ⟨_,hi,hz,_⟩ := little_properties ht' he
  obtain ⟨_,_,hz',hc,hx,hu,hp,ha⟩ := little_properties ht hne
  have h0 : φ 0 = 0 := by
    rw [(S i).length] at hs
    exact straightening_zero hs hz
  dsimp only
  refine ⟨Nat.div_pos ((all_strict h (all_positive h)).monotone hij) hn,?_,
    marked_period h ht hne hij hs,?_,⟨_,hz',h0⟩,hc.image _ φ.continuous.continuousOn,
    mem_image_of_mem _ hx,?_,relative_phases hs hi hl hn (by rw [hq]; exact hp),
    relative_contacts hs hi hl hn hx ?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := p (i+1))
    rw [hr,hq]
    exact all_strict h (all_positive h) (Nat.lt_succ_self j)
  · obtain ⟨A,ho,htA,hh⟩ := conjugate_power hs ((differentiable_quadraticMap c).iterate _).continuous
      hi (p (j+1) / p (i+1))
    obtain ⟨_,_,_,_,_,G,hv⟩ := little_data ht hne
    rw [little_eq G] at hl ⊢
    rw [← iterate_mul,hq,(S j).length] at hh
    rw [(S j).length]
    exact move_restriction G.thick hv ((differentiable_quadraticMap d).iterate _) ho
      (hl.trans htA) hh
  · simpa only [image_sdiff φ.injective,image_singleton] using hu.image φ φ.continuous.continuousOn
  · rw [hr,hq]
    exact ha

/-- The transition of the two plane homeomorphisms conjugates the
relative return on a neighborhood and identifies its entire filled set. -/
theorem level_composition {e : ℂ} {ψ : ℂ ≃ₜ ℂ}
    (h : SatelliteChain p H θ roots) (ht : c ∈ levelLocus S j)
    (hne : c ≠ roots j) (hij : i < j)
    (hs : Straightens ((quadraticMap c)^[p (i+1)]) (little S i c) d φ)
    (hs' : Straightens ((quadraticMap c)^[p (j+1)]) (little S j c) e ψ) :
    Straightens ((quadraticMap d)^[p (j+1) / p (i+1)]) (φ '' little S j c) e (φ.symm.trans ψ) := by
  obtain ⟨hl,he⟩ := earlier_level h ht hij
  refine relative_straightening hs ((differentiable_quadraticMap c).iterate _).continuous
    (little_properties hl he).2.1 (little_nesting h ht hne hij.le) ?_
  rw [← iterate_mul,Nat.mul_div_cancel' (divides h (Nat.succ_le_succ hij.le))]
  exact hs'

/-- Straightening at a single level gives simple satellite restrictions at
all deeper relative periods. The result uses no parameter tuning map. -/
theorem straightened_tower (h : SatelliteChain p H θ roots) (ht : ∀ j, c ∈ levelLocus S j)
    (hs : Straightens ((quadraticMap c)^[p (i+1)]) (little S i c) d φ) :
    d ∈ mandelbrotSet ∧ Injective (fun j : ℕ => (quadraticMap d)^[j] (0 : ℂ)) ∧
    Antitone (fun j => φ '' little S j c) ∧
    ∀ j, i < j → SimplyRenormalizable (p (j+1) / p (i+1)) d := by
  have hn (j : ℕ) := (earlier_level h (ht (j+1)) (Nat.lt_succ_self j)).2
  obtain ⟨_,hi,hz,_⟩ := little_properties (ht i) (hn i)
  have h0 : φ 0 = 0 := by
    rw [(S i).length] at hs
    exact straightening_zero hs hz
  refine ⟨mem_mandelbrotSet_iff.mpr (show (0 : ℂ) ∈ filled d by
    rw [← hs.filled_image]; exact ⟨_,hz,h0⟩),?_,
    fun _ j hj => image_mono (little_nesting h (ht j) (hn j) hj),?_⟩
  · have step (k : ℕ) : (quadraticMap d)^[k] 0 = φ ((quadraticMap c)^[p (i+1)*k] 0) := by
      obtain ⟨_,_,hd,hh⟩ := conjugate_power hs ((differentiable_quadraticMap c).iterate _).continuous hi k
      rw [iterate_mul,hh _ (hd hz),h0]
    intro a b he
    change (quadraticMap d)^[a] 0 = (quadraticMap d)^[b] 0 at he
    rw [step,step,φ.injective.eq_iff] at he
    have hu := congrArg (quadraticMap c) he
    rw [← iterate_succ_apply' (quadraticMap c),← iterate_succ_apply' (quadraticMap c),iterate_succ_apply,
      iterate_succ_apply (quadraticMap c) (p (i+1)*b),show quadraticMap c 0 = c by simp [quadraticMap]] at hu
    exact Nat.eq_of_mul_eq_mul_left (all_positive h _) (critical_injective (deep_of_levels h S ht) hu)
  · intro j hij
    obtain ⟨hr,hq,_,⟨B,W,hb,he⟩,hz',_,_,_,hp,_⟩ := relative_return h (ht j) (hn j) hij hs
    exact ⟨hr.trans hq,B,W,hb,he.symm ▸ hz',he.symm ▸ hp⟩

end LeanLibrary.SatelliteNesting
