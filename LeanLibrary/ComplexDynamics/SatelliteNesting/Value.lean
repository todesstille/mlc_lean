module

public import LeanLibrary.ComplexDynamics.SatelliteNesting.Composition

/-!
# Composition in the critical-value phase
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteNesting

open Complex Function Filter Set Metric Topology
open LeanLibrary.ConformalPullback LeanLibrary.ConformalTarget LeanLibrary.CriticalRenormalization
open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening LeanLibrary.MilnorGeometry
open LeanLibrary.PhaseCoincidence LeanLibrary.PolynomialLikeReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.ReturnFilledSet LeanLibrary.ReturnIntersection LeanLibrary.SatelliteSimplicity
open LeanLibrary.SatelliteTower LeanLibrary.SimplePhases LeanLibrary.TowerCriticalVisits
open LeanLibrary.TrappedReturn LeanLibrary.FullPlaneDomains LeanLibrary.ClosedPullback

variable {c d y : ℂ} {m : ℕ} {U D V A : Set ℂ} {G : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ}
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
variable {i : ℕ}
variable {S : ∀ i, LevelSector p H θ roots i} {j : ℕ}

def valueSet (S : ∀ i, LevelSector p H θ roots i) (i : ℕ) (c : ℂ) : Set ℂ :=
  quadraticMap c '' little S i c

theorem value_eq (G : Geometry c (S i).a (S i).b (S i).m ((S i).f c) y U D V) :
    valueSet S i c = trapped c ((S i).m+1) U := by
  rw [valueSet,little_eq G,(quadratic_onto c).image_preimage]

theorem value_invariant (ht : c ∈ levelLocus S i) (hne : c ≠ roots i) :
    MapsTo ((quadraticMap c)^[p (i+1)]) (valueSet S i c) (valueSet S i c) := by
  obtain ⟨_,_,_,_,_,G,_⟩ := little_data ht hne
  rw [value_eq G,(S i).length]
  exact mapsTo_iff_image_subset.mpr (trapped_onto G.piece).le

/-- The critical point of the return is its unique preimage of c in
the small set. Local injectivity detects its image under the conjugacy. -/
theorem value_normalization (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U)
    (hs : Straightens ((quadraticMap c)^[m+1]) (trapped c (m+1) U) d φ) :
    φ c = d := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := t.buffer.degree.special
  have hh : z ∈ trapped c (m+1) U := by
    rw [← t.exactSet] at hc ⊢
    rintro (_|j)
    · exact hz
    · rw [iterate_succ_apply,he]
      exact hc j
  obtain ⟨B,hb,hi,hk⟩ := hs.conjugates
  have hd := (critical_transfer (t.buffer.degree.analytic z hz)
    ((differentiable_quadraticMap d).analyticAt (φ z))
    (eventually_of_mem (hb.mem_nhds (hi hh)) hk)).mpr ((t.buffer.degree.critical z hz).mpr he)
  rw [deriv_quadraticMap,mul_eq_zero,or_iff_right (by norm_num : (2 : ℂ) ≠ 0)] at hd
  have h := hk z (hi hh)
  rw [he,hd] at h
  simpa [quadraticMap] using h

/-- On the straightened plane the old vertex is a non-dividing fixed
point. This statement concerns the full filled Julia set of d. -/
theorem old_vertex (ht : c ∈ levelLocus S i) (hne : c ≠ roots i)
    (hs : Straightens ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d φ) :
    φ c = d ∧ d ∈ mandelbrotSet ∧ φ ((S i).f c) ∈ filled d ∧
    IsFixedPt (quadraticMap d) (φ ((S i).f c)) ∧ IsConnected (filled d \ {φ ((S i).f c)}) := by
  obtain ⟨_,_,_,_,_,G,hc⟩ := little_data ht hne
  rw [value_eq G,(S i).length] at hs
  have he := value_normalization G.thick hc hs
  have hv := (trapped_cycle G.piece).vertex
  obtain ⟨_,_,hi,hh⟩ := hs.conjugates
  refine ⟨he,mem_mandelbrotSet_iff.mpr ?_,hs.filled_image ▸ mem_image_of_mem _ hv,?_,?_⟩
  · have hd : d ∈ filled d := by rw [← hs.filled_image]; exact ⟨_,hc,he⟩
    exact (filled_iter_iff d 0 1).mp (by simpa [quadraticMap] using hd)
  · exact (hh _ (hi hv)).symm.trans (congrArg φ (trapped_cycle G.piece).fixed)
  · have hu := (punctured_value_phase G.piece G.thick hc).image φ φ.continuous.continuousOn
    rwa [image_sdiff φ.injective,image_singleton,hs.filled_image] at hu

theorem move_value_restriction (t : Thickening c m U D V) (hc : c ∈ trapped c (m+1) U)
    (hg : Differentiable ℂ G) (ho : IsOpen A) (hi : trapped c (m+1) U ⊆ A)
    (hh : ∀ z ∈ A, φ ((quadraticMap c)^[m+1] z) = G (φ z)) :
    ∃ B W, QuadraticLike G B W ∧ staysIn G B = φ '' trapped c (m+1) U := by
  obtain ⟨B,W,k,hi'⟩ := restrict_thickening t hc
    (ho.preimage (differentiable_quadraticMap c).continuous) (preimage_mono hi)
  have hw : W ⊆ A := by
    have hu := image_mono (f := quadraticMap c) hi'
    rwa [(quadratic_onto c).image_preimage,(quadratic_onto c).image_preimage] at hu
  have hj : ∀ z ∈ B, φ ((quadraticMap c)^[m+1] z) = G (φ z) :=
    fun z hz => hh z (hw (k.buffer.strict (subset_closure hz)))
  have he := degree_transfer k.buffer.degree hg hj
  refine ⟨_,_,degree_quadratic_like he (image_domain _ k.buffer.source)
    (image_domain _ k.buffer.target) ?_,?_⟩
  · rw [← φ.image_closure]
    exact image_mono k.buffer.strict
  · rw [stays_transfer hj,k.exactSet]

/-- In the critical-value phase a straightening of one return carries
every deeper marked vertex with its exact relative period. The last
clause identifies the conjugacy if a deeper straightening is also given. -/
theorem value_composition (h : SatelliteChain p H θ roots)
    (ht : c ∈ levelLocus S j) (hne : c ≠ roots j) (hij : i < j)
    (hs : Straightens ((quadraticMap c)^[p (i+1)]) (valueSet S i c) d φ) :
    let r := p j / p (i+1)
    let q := p (j+1) / p (i+1)
    let L := φ '' valueSet S j c
    let x := φ ((S j).f c)
    d ∈ L ∧ L ⊆ filled d ∧ IsConnected L ∧ x ∈ L ∧ IsConnected (L \ {x}) ∧
      minimalPeriod (quadraticMap d) x = r ∧
      (∃ B W, QuadraticLike ((quadraticMap d)^[q]) B W ∧ staysIn ((quadraticMap d)^[q]) B = L) ∧
      SimplePhases d L q ∧
      (∀ a b : ℕ, a < q → b < q → a ≠ b →
        phase d L a ∩ phase d L b =
          if a % r = b % r then {(quadraticMap d)^[a] x} else ∅) ∧
      ∀ e ψ, Straightens ((quadraticMap c)^[p (j+1)]) (valueSet S j c) e ψ →
        Straightens ((quadraticMap d)^[q]) L e (φ.symm.trans ψ) := by
  obtain ⟨hl,he⟩ := earlier_level h ht hij
  have hi := value_invariant hl he
  have hn := all_positive h (i+1)
  have hr := Nat.mul_div_cancel' (divides h hij)
  have hq := Nat.mul_div_cancel' (divides h (Nat.succ_le_succ hij.le))
  have hk : valueSet S j c ⊆ valueSet S i c := image_mono (little_nesting h ht hne hij.le)
  obtain ⟨hp,_,_,_,_,G,hv⟩ := little_data ht hne
  have h0 := (old_vertex hl he hs).1
  have hx : (S j).f c ∈ valueSet S j c := by rw [value_eq G]; exact (trapped_cycle G.piece).vertex
  have hc : c ∈ valueSet S j c := by rwa [value_eq G]
  dsimp only
  refine ⟨⟨_,hc,h0⟩,(image_mono hk).trans hs.filled_image.le,?_,mem_image_of_mem _ hx,?_,
    divided_period hs hi hn (hk hx) hp (divides h hij),?_,relative_phases hs hi hk hn ?_,
    relative_contacts hs hi hk hn hx ?_,?_⟩
  · rw [value_eq G]
    exact (trapped_connected G.piece hv).image _ φ.continuous.continuousOn
  · rw [value_eq G,← image_singleton,← image_sdiff φ.injective]
    exact (punctured_value_phase G.piece G.thick hv).image _ φ.continuous.continuousOn
  · obtain ⟨A,ho,htA,hh⟩ := conjugate_power hs ((differentiable_quadraticMap c).iterate _).continuous
      hi (p (j+1) / p (i+1))
    rw [value_eq G] at hk ⊢
    rw [← iterate_mul,hq,(S j).length] at hh
    rw [(S j).length]
    exact move_value_restriction G.thick hv ((differentiable_quadraticMap d).iterate _) ho
      (hk.trans htA) hh
  · rw [hq,(S j).length,value_eq G,← G.thick.exactSet]
    exact (marked_simplicity G hv).2.2.1
  · rw [hr,hq,(S j).length,value_eq G,← G.thick.exactSet]
    exact fun _ _ ha hb ha' => G.phase_contact hp ha hb ha'
  · intro e ψ hj
    refine relative_straightening hs ((differentiable_quadraticMap c).iterate _).continuous hi hk ?_
    rw [← iterate_mul,hq]
    exact hj

end LeanLibrary.SatelliteNesting
