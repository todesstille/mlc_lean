module

public import LeanLibrary.ComplexDynamics.DelayedRayTargets.Result

/-! Continue each exterior sheet to the whole logarithmic half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HalfPlaneSheets



open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

open LeanLibrary.ExteriorSheets LeanLibrary.OrderedExteriorLift
open LeanLibrary.RayScalingEnds LeanLibrary.SideRectangles
variable {k j l : ℕ} {i : ℤ} {R : ℝ}

open LeanLibrary.DelayedRayTargets
variable {d : Family c p M V G}
local notation "H₊" => OrderedExteriorLift.half

theorem in_band (hr : 1 ≤ r) : slit ⊆ band r := by
  intro z hz
  exact ⟨hz.1,by linarith [hz.2.1],hz.2.2.trans_le hr⟩

theorem nested (hr : r ≤ R) : band r ⊆ band R :=
  fun _ hz => ⟨hz.1,(neg_le_neg hr).trans_lt hz.2.1,hz.2.2.trans_le hr⟩

theorem included (r : ℝ) : band r ⊆ H₊ := fun _ hz => hz.1

theorem choose_band (hz : 0 < z.re) : z ∈ band (|z.im|+1) :=
  ⟨hz,by linarith [neg_le_abs z.im],by linarith [le_abs_self z.im]⟩

structure OnBand (d : Family c p M V G) (r : ℝ) (B : ℂ → ℂ) : Prop where
  range : 1 ≤ r
  sheet : Sheet c p M V (band r) (point G) d.val.1 B
  inj : InjOn B (band r)
  eq : EqOn B (branch d) slit

theorem OnBand.equal (h : ExteriorChart c G) (hc : c ∈ filled c)
    (hb : OnBand d r B) (hd : OnBand d R D) : EqOn B D (band r ∩ band R) := by
  have he := in_slit in_polygon
  refine (hb.sheet.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hd.sheet.analytic.mono inter_subset_right)
    ((DelayedRayTargets.convex r).inter (DelayedRayTargets.convex R)).isPreconnected
    (z₀:=anchor) ⟨in_band hb.range he,in_band hd.range he⟩ ?_
  exact (hb.eq.trans hd.eq.symm).eventuallyEq_of_mem
    ((ExteriorSheets.target h hc).domain.mem_nhds he)

theorem on_band (h : ExteriorChart c G) (hc : c ∈ filled c) (hu : u ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hp : 0 < p) (d : Family c p M V G) (hr : 1 ≤ r) : ∃ B, OnBand d r B := by
  have hs := in_band hr
  have hx := in_slit in_polygon
  obtain ⟨B,hB,hi,he⟩ := DelayedRayTargets.strip h hc hu hv hm hp (hs hx) ((sheet d).hit _ hx)
  have ht : Sheet c p M V slit (point G) d.val.1 B :=
    ⟨hB.analytic.mono hs,fun t ht => hB.hit t (hs ht)⟩
  exact ⟨B,hr,hB,hi,common (ExteriorSheets.target h hc) hv hm ht (sheet d) hx he⟩

end LeanLibrary.HalfPlaneSheets
