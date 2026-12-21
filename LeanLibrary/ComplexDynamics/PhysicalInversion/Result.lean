module

public import LeanLibrary.ComplexDynamics.PhysicalInversion.Pairing

/-! PhysicalInversion — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalInversion

open Complex Function Set Filter Metric Topology
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorPolygon LeanLibrary.SquaringPolygon LeanLibrary.ExteriorSheets
open LeanLibrary.PeriodExtension LeanLibrary.LiftDifferentials LeanLibrary.KoenigsGerms
open LeanLibrary.StabilizedBranches LeanLibrary.SheetGerms LeanLibrary.RegularPullbacks
open LeanLibrary.StraightenedOrbits LeanLibrary.SatellitePlanes
variable {x y z c e M L a b : ℂ} {f g G u v U V B R : ℂ → ℂ}
variable {Φ A : ℂ ≃ₜ ℂ} {N p j n m : ℕ} {W : Set ℂ}

/-- The actual return is used only before the exit. In particular
there is no assumption that the exit cell avoids the large filled set. -/
theorem inverse_sheet (h : ExteriorChart e G) (hg : Before c e N Φ G)
    (hv : Linear ((quadraticMap c)^[j]) x a u v) (hV : Linear g y b U V)
    (hxy : Φ x = y) (ha : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L)
    (hm : Complex.exp M = b) (hl : Complex.exp L = a) (hj : N*p = j)
    (i : Family e p M V G) :
    Sheet c j L v (chamber Φ G) id (N*i.val.1) (physical Φ A i) := by
  have hh : ∀ w ∈ chamber Φ G, Hits c j L v (physical Φ A i w) (N*i.val.1) w := by
    rintro _ ⟨z,hz,rfl⟩
    rw [pairing h i hz]
    exact hit h hg hv hV hxy ha hm hj i hz
  exact ⟨fun _ hw => analytic_of_hit hv hl (physical_open h Φ A i hw)
    (((chamber_open Φ h).eventually_mem hw).mono hh),hh⟩

/-- While the whole cell can meet the filled set, a parametrized
disk near a side gives an independent extension over the whole disk.
Agreement is asserted on the connected piece through the chosen point. -/
theorem side_branch (hv : Linear ((quadraticMap c)^[j]) x a u v)
    (hl : Complex.exp L = a) (hs : Sheet c j L v W id m R)
    {Y : ℂ → ℂ} {D : Set ℂ} (ht : Target c D Y)
    (hn : ∀ t ∈ D, Y t ≠ (quadraticMap c)^[m] x)
    (hz : z ∈ D) (hw : Y z ∈ W) :
    ∃ B, Sheet c j L v D Y m B ∧
      ∀ K ⊆ D, IsPreconnected K → z ∈ K → MapsTo Y K W → EqOn (R ∘ Y) B K := by
  obtain ⟨B,hB,he⟩ := StabilizedBranches.extend ht hz hv hl hn (hs.hit _ hw)
  refine ⟨B,hB,fun K hk hc hx hm => ?_⟩
  have ha : ContinuousOn (R ∘ Y) K := fun t htk =>
    ((hs.analytic _ (hm htk)).comp (ht.analytic t (hk htk))).continuousAt.continuousWithinAt
  exact agree ht hk hc hv hl ha (hB.analytic.continuousOn.mono hk)
    (fun t htk => hs.hit _ (hm htk)) (fun t htk => hB.hit _ (hk htk)) hx he.symm

theorem tower {P : Plane} {i d k : ℕ} (h : Chart P i d c e Φ)
    (hc : c ∈ P.X i n) (hi : i < d) (hd : d ≤ k) (hk : k < n)
    (hg : Before c e (period P i d) Φ (seriesAt e))
    (hv : Linear ((quadraticMap c)^[period P i k]) (tip P i k c) (P.mark i k c) u v)
    (hV : Linear ((quadraticMap e)^[period P d k]) (tip P d k e) (P.mark d k e) U V)
    (hm : Complex.exp M = P.mark d k e) (hl : Complex.exp L = P.mark i k c)
    (ha : Lift (u ∘ Φ.symm ∘ V) (U ∘ Φ ∘ v) A M L)
    (s : Family e (period P d k) M V (seriesAt e)) :
    Sheet c (period P i k) L v (chamber Φ (seriesAt e)) id (period P i d*s.val.1)
      (physical Φ A s) := by
  have he := (h.parameter hc hi (hd.trans hk.le)).2.2
  have hx := (SignedPhaseGeometry.marked (P.drop d).main he).2.2
  exact inverse_sheet (chosen_chart hx) hg hv hV (h.repelling_pair hc hi hd hk).match_pt ha
    hm hl (period_split P hi.le hd) s

end LeanLibrary.PhysicalInversion
