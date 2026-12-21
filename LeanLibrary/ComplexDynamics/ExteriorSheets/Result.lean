module

public import LeanLibrary.ComplexDynamics.ExteriorSheets.Disjoint

/-! ExteriorSheets — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorSheets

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

open MeasureTheory LeanLibrary.PeriodIntegrals

theorem cover_one (h : ExteriorChart c G) (hc : c ∈ filled c) (hu : u ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hp : m < p) (hx : x ∈ polygon) (hh : Hits c p M V z m (point G x)) :
    ∃ (i : Family c p M V G) (k : ℤ × ℤ), z + shift M k ∈ domain i := by
  obtain ⟨B,hB,he⟩ := StabilizedBranches.extend (target h hc) (in_slit hx) hv hm (no_cycle h hu m) hh
  let l := ⌊(B anchor).im / (2*Real.pi)⌋
  let D := fun v => B v+((-l:ℤ):ℂ)*vertical
  have hd : (D anchor).im ∈ Ico 0 (2*Real.pi) := by
    simpa [D,vertical,sub_eq_add_neg] using (floor_strip (a := (B anchor).im)
      (by positivity : 0 < 2*Real.pi) l).mpr rfl
  let i : Family c p M V G := ⟨(m,D anchor),hp,hd,D,translated hB (-l),rfl⟩
  have hi : Sheet c p M V slit (point G) m (branch i) := sheet i
  have hs := common (target h hc) hv hm hi (translated hB (-l)) (in_slit in_polygon) (based i)
  refine ⟨i,(0,-l),x,hx,?_⟩
  rw [hs (in_slit hx)]
  simp [he,shift]

theorem cover (h : ExteriorChart c G) (hl : Lands G 1 β) (hc : c ∈ filled c)
    (hu : u ∈ filled c) (hn : u ≠ β) (hp : 0 < p)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a) :
    ∀ᵐ z : ℂ, z ∉ stays M V (filled c) →
      ∃ (i : Family c p M V G) (k : ℤ × ℤ), z + shift M k ∈ domain i := by
  filter_upwards [late_visits h hl hu hn hv hm] with z hz hs
  obtain ⟨n,h₁,h₂⟩ := ((hz hs).and (SheetGerms.normalize hv hm z)).exists
  obtain ⟨m,⟨x,hx,he⟩,_⟩ := h₁
  obtain ⟨k,hk⟩ := h₂ m (point G x) he.symm
  obtain ⟨i,l,hi⟩ := cover_one h hc hu hv hm (Nat.mod_lt _ hp) hx hk
  exact ⟨i,k+l,by rw [shift_add,← add_assoc];exact hi⟩

theorem supported (h : ExteriorChart c G) (hl : Lands G 1 β) (hc : c ∈ filled c)
    (hu : u ∈ filled c) (hn : u ≠ β) (hp : 0 < p)
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (hb : ∀ᵐ z : ℂ, z ∈ stays M V (filled c) → B z = 0) :
    Supported M (domain (c := c) (p := p) (M := M) (V := V) (G := G)) B := by
  filter_upwards [cover h hl hc hu hn hp hv hm,hb] with z hz he _ hh
  exact hz (fun h' => hh (he h'))

end LeanLibrary.ExteriorSheets
