module

public import LeanLibrary.ComplexDynamics.TraceBarrier.Inside

/-! Confinement through an open chart, without a path-connectedness assumption. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TraceBarrier

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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

/-- Only the image of the upper half-disk and of the trace need avoid D.
A chart need not have an inverse on its full image. -/
theorem Barrier.confine (h : Barrier S a u v) (hs : S ⊆ ball a r)
    (hp : ContinuousOn P (closedBall a r))
    (ho : ∀ x ∈ ball a r, 𝓝 (P x) ≤ map P (𝓝 x))
    (hd : IsPreconnected D) (ha : P a ∈ closure D)
    (he : ∀ x ∈ closedBall a r, P x ∈ D → x.im < a.im ∧ x ∉ S) :
    D ⊆ P '' (ball a r ∩ {x | x.im < a.im}) := by
  let V := {x : ℂ | x ∈ ball a r ∧ x.im < a.im ∧ Crossed S u v x}
  have hv : V ⊆ closedBall a r := fun _ hx => ball_subset_closedBall hx.1
  have hc : closure V ⊆ closedBall a r := isClosed_closedBall.closure_subset_iff.mpr hv
  have hC := ((isCompact_closedBall _ _).closure_of_subset hv).image_of_continuousOn (hp.mono hc)
  have help (x) (hx : x ∈ closure V) (hx' : P x ∈ D) :
      x ∈ ball a r ∧ x.im < a.im ∧ Crossed S u v x := by
    obtain ⟨hl,hn⟩ := he x (hc hx) hx'
    obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
      (h.locally hl.le hn)).exists
    have hh := (hz' hz.2.1.le).mp hz.2.2
    exact ⟨h.inside hs hl hh,hl,hh⟩
  have near (x) (hx : x ∈ ball a r) (hl : x.im ≤ a.im) (hn : x ∉ S)
      (hw : Crossed S u v x) : ∀ᶠ z in 𝓝 (P x), z ∈ D → z ∈ P '' closure V := by
    apply Filter.Eventually.filter_mono (ho x hx)
    apply eventually_map.mpr
    filter_upwards [isOpen_ball.mem_nhds hx,h.locally hl hn] with y hy hy' hy''
    have h₁ := (he y (ball_subset_closedBall hy) hy'').1
    exact ⟨y,subset_closure (show y ∈ V from ⟨hy,h₁,(hy' h₁.le).mpr hw⟩),rfl⟩
  have hr := pos_of_mem_ball (hs h.left)
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp ha).and_eventually
    (near a (mem_ball_self hr) le_rfl h.avoids h.start)).exists
  have hD : D ⊆ P '' closure V := by
    apply trap hd hC.isClosed hz (hz' hz)
    rintro _ ⟨hy,x,hx,rfl⟩
    obtain ⟨hb,hl,hw⟩ := help x hx hy
    exact near x hb hl.le (he x (hc hx) hy).2 hw
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hD hy
  obtain ⟨hb,hl,_⟩ := help x hx hy
  exact ⟨x,⟨hb,hl⟩,rfl⟩

end LeanLibrary.TraceBarrier
