module

public import LeanLibrary.ComplexDynamics.PrepetalCollar.Glue

/-! PrepetalCollar — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrepetalCollar
open LeanLibrary.SelectedInverse LeanLibrary.CriticalChartBox LeanLibrary.AttractingSector
open LeanLibrary.OrbitComparison

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport LeanLibrary.MovingMark
open LeanLibrary.CriticalTransit
open Complex Function Set Filter Metric Topology

variable {F G X Y : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ}
variable {S K : Set ℂ} {r ε : ℝ} {D : ℕ → ℂ → Prop}

variable {R P : ℝ}

variable {M : ℕ → ℝ} {D₀ : ℕ → Set ℂ}

structure Solves (f g : ℂ → ℂ) (V S : Set ℂ) (v : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ v S
  domain : MapsTo v S V
  solves : EqOn (f ∘ v) g S

def united (R : ℝ) (F : ℕ → ℂ → ℂ) (u : ℂ → ℂ) (G Y : ℕ → ℂ → ℂ) :=
  fun i => join R (pick F u G i) (Y i)

/-- The core needs regularity only on a fixed compact set. The outer
piece can be ramified except at the single marked comparison point. -/
theorem fill (h : 2 ≤ R) (hm : Tendsto M atTop atTop)
    (hc : ∀ z ∈ core R, Regular F G f g u z)
    (hd : ∀ z ∈ core R, ∀ᶠ p in along (u z), p.2 ∈ D₀ p.1)
    (ht : ∀ᶠ i in atTop, Solves (F i) (G i) (D₀ i) (endSet R (M i)) (Y i))
    (hy : Tendsto (fun i => Y i (pin R)) atTop (𝓝 (u (pin R)))) :
    ∀ᶠ i in atTop, Solves (F i) (G i) (D₀ i) (band (M i)) (united R F u G Y i) ∧
      (∀ z ∈ core R, united R F u G Y i =ᶠ[𝓝 z] pick F u G i) ∧
      (∀ z ∈ endSet R (M i), united R F u G Y i =ᶠ[𝓝 z] Y i) := by
  have hh := persist (D := fun i z => z ∈ D₀ i) (core_compact R) hc hd
  have hp := mem_of_mem_nhds (pin_in h)
  have he := hc _ hp.1
  have hw := hm.eventually (eventually_ge_atTop (R+2))
  have hi {i : ℕ} (hm : R+2 ≤ M i) : rim R ⊆ endSet R (M i) :=
    fun _ hz => ⟨box_band hm hz.1,hz.2⟩
  have hx : Tendsto (fun i => pick F u G i (pin R)) atTop (𝓝 (u (pin R))) :=
    he.motion.limit.eval tendsto_id tendsto_const_nhds
  have ha : ∀ᶠ i in atTop, pick F u G i =ᶠ[𝓝 (pin R)] Y i := by
    refine one_mark h he.source he.simple hx hy ?_
    filter_upwards [hh,ht,hw] with i hb hu hw'
    exact ⟨(hb _ hp.1).2.1.continuousAt,(hu.analytic _ (hi hw' hp)).continuousAt,
      fun _ hz => (hb _ hz.1).2.2.1.trans (hu.solves (hi hw' hz)).symm⟩
  filter_upwards [hh,ht,hw,ha] with i hb hu hw' heq
  have hj := glue h hw' (fun z hz => (hb z hz).2.1) hu.analytic heq
  let V := united R F u G Y i
  have hs (z) (hz : z ∈ band (M i)) :
      AnalyticAt ℂ V z ∧ V z ∈ D₀ i ∧ F i (V z) = G i z := by
    by_cases h₁ : R ≤ scale z
    · have h₂ : z ∈ endSet R (M i) := ⟨hz,h₁⟩
      have hh' : V =ᶠ[𝓝 z] Y i := hj.2 _ h₂
      refine ⟨(hu.analytic _ h₂).congr hh'.symm,?_⟩
      rw [hh'.self_of_nhds]
      exact ⟨hu.domain h₂,hu.solves h₂⟩
    have h₂ := core_iff.mpr (show z ∈ target ∧ scale z ≤ R+2 from ⟨hz.1,by linarith⟩)
    have hh' : V =ᶠ[𝓝 z] pick F u G i := hj.1 _ h₂
    refine ⟨(hb _ h₂).2.1.congr hh'.symm,?_⟩
    rw [hh'.self_of_nhds]
    exact ⟨(hb _ h₂).1,(hb _ h₂).2.2.1⟩
  exact ⟨⟨fun z hz => (hs z hz).1,fun _ hz => (hs _ hz).2.1,fun _ hz => (hs _ hz).2.2⟩,hj⟩

end LeanLibrary.PrepetalCollar
