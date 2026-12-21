module

public import LeanLibrary.ComplexDynamics.RotationSheets.Trap

/-! Bounded components in the log plane over a wake. -/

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

def punctured (x : ℂ) := baseSet \ {x}

/-- A component avoiding the root cannot leave its own sheet through
another logarithmic lift of the same root. -/
theorem Section.confined (e : Section P V) (hp : x ∈ P '' V) (h : IsPreconnected S)
    (hs : S ⊆ punctured x)
    (ho : ∀ c ∈ V, c ≠ param x → ∀ᶠ u in 𝓝 c, u ∈ mandelbrotSet → u ∈ V)
    (hy : y ∈ S) (hy' : y ∈ P '' V) : S ⊆ P '' V := by
  apply trap h e.closed hy hy'
  rintro z ⟨hz,hz'⟩
  obtain ⟨hc,he⟩ := e.on_sheet hz'
  have hn : param z ≠ param x := by
    intro he'
    apply (hs hz).2
    exact he.symm.trans ((congrArg P he').trans (e.on_sheet hp).2)
  filter_upwards [e.near hz',(param_analytic z).continuousAt.tendsto.eventually
    (ho _ hc hn)] with u h₁ h₂
  exact fun hu => h₁ (h₂ (hs hu).1)

def BoundedLimb (x : ℂ) (D : Set ℂ) :=
  Bornology.IsBounded D ∧ ∃ y ∈ punctured x, D = connectedComponentIn (punctured x) y

theorem over_wake (hw : WakeData ξ η k (param x))
    (hv : closedWake ξ η (param x) ⊆ outside)
    (h : IsConnected S) (ht : MapsTo param S (mandelbrotSet ∩ openWake ξ η (param x)))
    (hx : x ∈ closure S) :
    ∃ D, BoundedLimb x D ∧ S ⊆ D ∧ MapsTo param D (closedWake ξ η (param x)) ∧
      InjOn param (insert x D) := by
  let V := closedWake ξ η (param x)
  have hc : param x ∈ V := by unfold V;rw [wake_formula hw];exact mem_insert _ _
  obtain ⟨P,e,he⟩ := section_exists hc hv (closed_wake_continuum hw).1
  have hp : x ∈ P '' V := ⟨_,hc,he⟩
  have hs : MapsTo param S V := fun _ h => ⟨(ht h).1,subset_closure (ht h).2⟩
  have hi := e.includes h.isPreconnected hs hx hp
  have hn : param x ∉ openWake ξ η (param x) := by
    have hh : param x ∈ frontier (openWake ξ η (param x)) :=
      (show param x ∈ mandelbrotSet ∩ frontier (openWake ξ η (param x)) by
        rw [root_in_plane hw];exact mem_singleton _).2
    intro h'
    exact hh.2 (by rwa [(wake_open hw).interior_eq])
  have hu : S ⊆ punctured x := by
    intro z hz
    refine ⟨(ht hz).1,?_⟩
    rintro (rfl : z = x)
    exact hn (ht hz).2
  obtain ⟨y,hy⟩ := h.nonempty
  let D := connectedComponentIn (punctured x) y
  have hh : D ⊆ P '' V := by
    apply e.confined hp isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) _ (mem_connectedComponentIn (hu hy)) (hi hy)
    intro c hc' hc''
    rw [show V = _ from wake_formula hw,mem_insert_iff] at hc'
    have ho := (hc'.resolve_left hc'').2
    exact ((wake_open hw).eventually_mem ho).mono fun _ hv hm => ⟨hm,subset_closure hv⟩
  have hb := (e.compact.image_of_continuousOn
    (fun c h => (e.continuous c h).continuousWithinAt)).isBounded.subset hh
  refine ⟨D,⟨hb,y,hu hy,rfl⟩,h.isPreconnected.subset_connectedComponentIn hy hu,
    fun _ hz => (e.on_sheet (hh hz)).1,?_⟩
  have ha : insert x D ⊆ P '' V := insert_subset hp hh
  exact fun u hu v hv heq =>
    (e.on_sheet (ha hu)).2.symm.trans ((congrArg P heq).trans (e.on_sheet (ha hv)).2)

end LeanLibrary.RotationSheets
