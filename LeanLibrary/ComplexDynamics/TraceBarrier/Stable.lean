module

public import LeanLibrary.ComplexDynamics.TraceBarrier.Start

/-! The square-root test is locally constant off the trace on the lower side. -/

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

def Faces (x y : ℂ) : Prop := 0 < x.re*y.re + x.im*y.im

theorem Faces.symm (h : Faces x y) : Faces y x := by
  rwa [Faces,mul_comm y.re,mul_comm y.im]

theorem Faces.ne (h : Faces x y) : x ≠ 0 := by
  rintro rfl
  simp [Faces] at h

theorem Faces.div (h : Faces x y) : 0 < (x/y).re := by
  rw [div_re,← add_div]
  exact div_pos h (normSq_pos.mpr h.symm.ne)

theorem faces_of_close (h : ‖x-y‖ < ‖y‖) : Faces x y := by
  have hh : normSq (x-y) < normSq y := by
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq];gcongr
  simp only [normSq_apply,sub_re,sub_im] at hh
  unfold Faces
  nlinarith [sq_nonneg x.re,sq_nonneg x.im]

theorem Barrier.stable (h : Barrier S a u v) (hx : x.im ≤ a.im) (hy : y.im ≤ a.im)
    (hd : ∀ z ∈ S, Faces (z-y) (z-x)) (hc : Crossed S u v x) : Crossed S u v y := by
  obtain ⟨g,hg,he,hu,hv⟩ := hc
  let f := fun z : ℂ => ((z-y)/(z-x)).sqrt * g z
  have hs (z) (hz : z ∈ S) : (f z)^2 = z-y := by
    unfold f
    rw [mul_pow,Complex.sq_sqrt,he z hz,div_mul_cancel₀ _ (hd z hz).symm.ne]
  have hq (z) (hz : z ∈ S) (hz' : z.im = a.im) :=
    quadrant_same (w := g z) (v := f z)
      (by
        have hn : g z ≠ 0 := fun he' => (hd z hz).symm.ne (by rw [← he z hz,he'];simp)
        unfold f
        rw [mul_div_cancel_right₀ _ hn]
        exact sqrt_right (hd z hz).div.le (div_ne_zero (hd z hz).ne (hd z hz).symm.ne))
      (by rw [hs z hz,sub_im,hz'];linarith) (by rw [he z hz,sub_im,hz'];linarith)
  refine ⟨f,?_,hs,(hq _ h.left h.left_im).1 hu,(hq _ h.right h.right_im).2 hv⟩
  intro z hz
  have hh : ContinuousAt (fun z : ℂ => (z-y)/(z-x)) z :=
    (continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (hd z hz).symm.ne
  exact ((Complex.continuousAt_sqrt (Or.inl (hd z hz).div.le)).comp
    (f := fun z : ℂ => (z-y)/(z-x)) hh).continuousWithinAt.mul (hg z hz)

theorem Barrier.locally (h : Barrier S a u v) (hx : x.im ≤ a.im) (hn : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y.im ≤ a.im → (Crossed S u v y ↔ Crossed S u v x) := by
  obtain ⟨z,hz,hm⟩ := h.compact.exists_isMinOn ⟨u,h.left⟩ (continuous_id.dist
    (continuous_const (y := x))).continuousOn
  have hp : 0 < dist z x := dist_pos.mpr (fun he => hn (he ▸ hz))
  filter_upwards [ball_mem_nhds x hp] with y hy hy'
  have hd (w) (hw : w ∈ S) : Faces (w-y) (w-x) := by
    apply faces_of_close
    rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm,← dist_eq_norm]
    exact (mem_ball.mp hy).trans_le (hm hw)
  exact ⟨h.stable hy' hx (fun w hw => (hd w hw).symm),h.stable hx hy' hd⟩

end LeanLibrary.TraceBarrier
