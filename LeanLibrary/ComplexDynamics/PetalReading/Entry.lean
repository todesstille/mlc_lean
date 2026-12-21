module

public import LeanLibrary.ComplexDynamics.PetalReading.Limits

/-! PetalReading — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalReading

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

variable (b : Run d p l C δ P Q)
include b

theorem Run.entry (hZ : Reference Qzero Z) (hz : 1 < (coord z + m).re)
    (he : (quadraticMap (1/4))^[m] z = start Z (coord z + m)) {S : Set ℂ} (hs : S ∈ 𝓝 (coord z)) :
    ∀ᶠ q in along z, ready (d q.1) l m C δ (P q.1) (p q.1) q.2 ∧
      clock (d q.1) m C δ (P q.1) (p q.1) q.2 ∈ S := by
  let t := coord z + m
  have ht : target ∈ 𝓝 t :=
    (continuous_re.continuousAt.eventually (le_mem_nhds hz))
  have hs' : ∀ᶠ w : ℂ in 𝓝 t, w-m ∈ S := by
    have hh := (continuousAt_id (x := t)).sub_const (m:ℂ)
    exact hh.eventually (by simpa [t] using hs)
  have hc : ∀ᶠ w : ℂ in 𝓝 t, w-m ∈ S ∧ 1 < w.re ∧ w.re < t.re+1 :=
    hs'.and ((continuous_re.continuousAt.eventually (lt_mem_nhds hz)).and
      (continuous_re.continuousAt.eventually (gt_mem_nhds (lt_add_one _))))
  have h := inverse_near (b.moves hZ hz) (start_inj hZ) ht (B := {w | w-m ∈ S ∧
    1 < w.re ∧ w.re < t.re+1}) hc
  have hg := (b.advance z m).pair
  rw [he] at hg
  filter_upwards [hg.eventually h,index_limit.eventually (b.data.and b.member),
    index_limit.eventually (b.large_real.eventually (eventually_gt_atTop (t.re+1+l+C)))]
      with q hq h₁ h₂
  obtain ⟨x,⟨hx,hx₁,hx₂⟩,h₃⟩ := hq
  change t.re+1+l+C < (d q.1:ℝ) at h₂
  have hw : x ∈ gate (d q.1) C δ (p q.1) :=
    ⟨h₁.2,hx₁,by linarith [Nat.cast_nonneg (α := ℝ) l]⟩
  have hf : row (d q.1) (P q.1) (p q.1) x = LeanLibrary.RootPetal.advance (d q.1) m (p q.1) q.2 := h₃
  exact ⟨⟨_,hw,by linarith,hf⟩,by rwa [h₁.1.value hw hf]⟩

theorem Run.clock_limit (hZ : Reference Qzero Z) (hz : 1 < (coord z + m).re)
    (he : (quadraticMap (1/4))^[m] z = start Z (coord z + m)) :
    Joint (fun i => clock (d i) m C δ (P i) (p i)) z (coord z) := by
  intro S hs
  exact (b.entry hZ hz he hs).mono fun _ h => h.2

end LeanLibrary.PetalReading
