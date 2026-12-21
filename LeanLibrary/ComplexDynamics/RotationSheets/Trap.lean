module

public import LeanLibrary.ComplexDynamics.RotationSheets.Inverse

/-! A compact section lifts a separation at the root to the log plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationSheets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem trap (h : IsPreconnected S) (hc : IsClosed V) (hx : x ∈ S) (hv : x ∈ V)
    (ho : ∀ z ∈ S ∩ V, ∀ᶠ u in 𝓝 z, u ∈ S → u ∈ V) : S ⊆ V := by
  let U := interior (Sᶜ ∪ V)
  have he : S ∩ V ⊆ U := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho z hz] with u hu
    exact or_iff_not_imp_left.mpr fun h => hu (notMem_compl_iff.mp h)
  have hh : S ⊆ U ∪ Vᶜ := by
    intro z hz
    by_cases hz' : z ∈ V
    · exact Or.inl (he ⟨hz,hz'⟩)
    exact Or.inr hz'
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hu,hv'⟩ := h U Vᶜ isOpen_interior hc.isOpen_compl hh
    ⟨x,hx,he ⟨hx,hv⟩⟩ ⟨y,hy,hn⟩
  exact hv' ((show z ∈ Sᶜ ∪ V from interior_subset hu).resolve_left (notMem_compl_iff.mpr hz))

structure Section (P : ℂ → ℂ) (V : Set ℂ) : Prop where
  domain : V ⊆ outside
  compact : IsCompact V
  continuous : ∀ c ∈ V, ContinuousAt P c
  inverse : ∀ c ∈ V, param (P c) = c

theorem section_exists (hx : param x ∈ V) (hv : V ⊆ outside) (hc : IsCompact V) :
    ∃ P, Section P V ∧ P (param x) = x := by
  obtain ⟨s,hs,he⟩ := two_choices x
  exact ⟨sectionAt s x,⟨hv,hc,fun c h => section_continuous hs x (hv h),
    fun c h => section_value hs (hv hx) he (hv h)⟩,section_center _ _⟩

theorem Section.closed (e : Section P V) : IsClosed (P '' V) :=
  (e.compact.image_of_continuousOn (fun c h => (e.continuous c h).continuousWithinAt)).isClosed

theorem Section.on_sheet (e : Section P V) (hx : x ∈ P '' V) :
    param x ∈ V ∧ P (param x) = x := by
  obtain ⟨c,hc,rfl⟩ := hx
  rw [e.inverse c hc]
  exact ⟨hc,rfl⟩

theorem Section.near (e : Section P V) (hx : x ∈ P '' V) :
    ∀ᶠ z in 𝓝 x, param z ∈ V → z ∈ P '' V := by
  obtain ⟨hc,he⟩ := e.on_sheet hx
  obtain ⟨U,hu,hj⟩ := local_sheet (e.domain hc)
  have ht := (e.continuous _ hc).comp (param_analytic x).continuousAt
  have hn : U ∈ 𝓝 ((P ∘ param) x) := by rwa [comp_apply,he]
  filter_upwards [hu,ht.preimage_mem_nhds hn] with z hz hz'
  intro hc'
  exact ⟨_,hc',hj (show P (param z) ∈ U from hz') hz (e.inverse _ hc')⟩

theorem Section.includes (e : Section P V) (h : IsPreconnected S)
    (hs : MapsTo param S V) (hx : x ∈ closure S) (hp : x ∈ P '' V) : S ⊆ P '' V := by
  have hh := Filter.Frequently.exists ((mem_closure_iff_frequently.mp hx).and_eventually (e.near hp))
  obtain ⟨z,hz,he⟩ := hh
  refine trap h e.closed hz (he (hs hz)) ?_
  intro u hu
  exact (e.near hu.2).mono fun _ he' ht => he' (hs ht)

end LeanLibrary.RotationSheets
