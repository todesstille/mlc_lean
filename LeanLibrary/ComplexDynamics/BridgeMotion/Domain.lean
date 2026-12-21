module

public import LeanLibrary.ComplexDynamics.HighTransit.Result

/-! The univalent map that realizes a return to the prescribed translate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BridgeMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

def endpoint (h : ℂ → ℂ) (a : ℂ) (W : ℂ → ℂ) (N n : ℕ) (z : ℂ) :=
  (liftMap h a)^[n] (extended h a W N z)

def allowed (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (W : ℂ → ℂ) (N n : ℕ) :=
  {z | z ∈ wide N ∧ ∀ i ≤ n, endpoint h a W N i z ∈ theta a D}

theorem flight (hz : z ∈ allowed h a D W N n) :
    Flight h a D n (extended h a W N z) (endpoint h a W N n z) := ⟨rfl,hz.2⟩

theorem reach (b : Bridge h a D W N n w z) : z ∈ allowed h a D W N n :=
  ⟨b.right,b.flight.stays⟩

variable (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)

include p hn in
theorem analytic (n : ℕ) : AnalyticOnNhd ℂ (endpoint h a W N n) (allowed h a D W N n) :=
  fun _ hz => ((flight hz).analytic p).comp (p.wide_analytic hn _ hz.1)

include p hn in
theorem open_allowed (n : ℕ) : IsOpen (allowed h a D W N n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hh : ∀ᶠ t in 𝓝 z, ∀ i ∈ Finset.range (n+1), endpoint h a W N i t ∈ theta a D := by
    refine (eventually_all_finite (Finset.range (n+1)).finite_toSet).mpr ?_
    intro i hi
    have hu : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hz' : z ∈ allowed h a D W N i := ⟨hz.1,fun j hj => hz.2 j (le_trans hj hu)⟩
    exact (analytic p hn i _ hz').continuousAt (isOpen_interior.mem_nhds (hz.2 i hu))
  filter_upwards [hh,(wide_open N).mem_nhds hz.1] with _ ht hw
  exact ⟨hw,fun i hi => ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

include p hn in
theorem unique (n : ℕ) : InjOn (endpoint h a W N n) (allowed h a D W N n) := by
  intro z hz t ht e
  have he := (flight hz).unique p (show Flight h a D n (extended h a W N t)
    (endpoint h a W N n z) from ⟨e.symm,ht.2⟩)
  apply p.wide_unique hn hz.1 ht.1
  rw [projected,comp_apply,comp_apply,he]

end LeanLibrary.BridgeMotion
