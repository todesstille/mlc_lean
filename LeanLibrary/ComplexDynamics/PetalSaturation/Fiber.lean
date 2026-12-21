module

public import LeanLibrary.ComplexDynamics.CylinderOrbit.Result

/-! Descent of invariant sets through a signed Fatou cylinder. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalSaturation

open Complex Function Set Filter Metric Topology
open LeanLibrary.InouShishikura LeanLibrary.FatouStrip LeanLibrary.CylinderGerm
open LeanLibrary.CylinderOrbit LeanLibrary.PetalProjection LeanLibrary.CylinderProjection
open LeanLibrary.LogarithmicRotation LeanLibrary.CubicLog

variable {x y s b : ℂ} {f F φ : ℂ → ℂ} {V E S : Set ℂ} {l n : ℕ}
variable {p : PetalData f V}
open LeanLibrary.SheetVertex LeanLibrary.InouShishikuraDomain

/-- Membership may be tested anywhere along a finite orbit in the domain.
No assumption on the next image being in the domain is required. -/
def Saturated (f : ℂ → ℂ) (V E : Set ℂ) : Prop :=
  ∀ x ∈ V, f x ∈ E ↔ x ∈ E

theorem Saturated.orbit (h : Saturated f V E)
    (ho : ∀ i < n, f^[i] x ∈ V) : f^[n] x ∈ E ↔ x ∈ E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',h _ (ho n (Nat.lt_succ_self _))]
    exact ih fun i hi => ho _ (Nat.lt_succ_of_lt hi)

theorem Saturated.travel (h : Saturated f V E) (ho : ParabolicReturn.Travel f V n x y) :
    y ∈ E ↔ x ∈ E := by
  rw [← ho.endpoint]
  exact h.orbit fun i hi => (ho.path i hi.le).1

theorem Saturated.shift (h : Saturated f V E) (ho : Shift p x y n) :
    y ∈ E ↔ x ∈ E := by
  rw [← ho.2.1]
  exact h.orbit fun i hi => p.domain (ho.2.2 i hi.le)

def projected (p : PetalData f V) (s : ℂ) (E : Set ℂ) : Set ℂ :=
  CylinderGerm.read p s '' (p.region ∩ E)

theorem Saturated.fiber (h : Saturated f V E) (hs : Sign s)
    (hx : x ∈ p.region) (hy : y ∈ p.region)
    (he : CylinderGerm.read p s y = CylinderGerm.read p s x) :
    y ∈ E ↔ x ∈ E := by
  rcases le_total (p.coord x).re (p.coord y).re with hl|hl
  · obtain ⟨_,hm⟩ := reach_right hs hx hy hl he
    exact h.shift hm
  obtain ⟨_,hm⟩ := reach_right hs hy hx hl he.symm
  exact (h.shift hm).symm

theorem Saturated.mem (h : Saturated f V E) (hs : Sign s) (hx : x ∈ p.region) :
    CylinderGerm.read p s x ∈ projected p s E ↔ x ∈ E := by
  constructor
  · rintro ⟨y,⟨hy,hE⟩,he⟩
    exact (h.fiber hs hx hy he).mp hE
  exact fun hE => ⟨x,⟨hx,hE⟩,rfl⟩

theorem Saturated.critical (h : Saturated f V E) (p : PetalData f V) (hs : Sign s) :
    criticalValue ∈ projected p s E ↔ criticalValue ∈ E := by
  simpa only [read_mark p hs] using h.mem hs p.value

theorem open_projected (p : PetalData f V) (hs : Sign s) (h : IsOpen E) :
    IsOpen (projected p s E) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨ha,hd⟩ := CylinderGerm.regular hs hx.1
  rw [← ha.hasStrictDerivAt.map_nhds_eq hd]
  apply Filter.mem_map.mpr
  exact mem_of_superset ((p.openRegion.inter h).mem_nhds hx)
    (subset_preimage_image _ _)

end LeanLibrary.PetalSaturation
