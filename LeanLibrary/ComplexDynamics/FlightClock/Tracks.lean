module

public import LeanLibrary.ComplexDynamics.FlightClock.Labels

/-! FlightClock — Tracks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightClock

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.TurnQuotient LeanLibrary.FiniteRayCuts LeanLibrary.ParabolicRoots
open LeanLibrary.PeriodicParameterPair
variable {F : ℕ → ℝ → ℂ → ℂ}

/-- One fixed sign describes a whole ray, with every phase inside
one small disc independent of the window number. -/
def Tracks (q N : ℕ) (D : ℝ) (w e : ℂ) (A : ℝ) : Prop :=
  ∀ r : ℕ, ∀ b ∈ Icc (1:ℝ) (2^q),
    ∃ s : ℂ, ‖s+2*D‖ ≤ D/1024 ∧
      parameterRay w (A*b / 2^(r*q)) = plane q (e / (((N+r:ℕ):ℂ)-s))

theorem tracked (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (he : e = 1 ∨ e = -1)
    (hf : F = problem n m M C δ Y G v e) :
    Tracks (n+1) N D (paramPhase (anchor n N D e F h)) e (height n D e F N h) := by
  intro r y hy
  have ht : y*h ∈ interval n h :=
    ⟨le_mul_of_one_le_left g.ht.le hy.1,mul_le_mul_of_nonneg_right hy.2 g.ht.le⟩
  have hh := exact_height g b he hf r ht
  have hh' : height n D e F N h*y/2^(r*(n+1)) = height n D e F (N+r) (y*h) := by
    apply (div_eq_iff (by positivity)).mpr
    apply mul_right_cancel₀ g.ht.ne'
    linarith
  have hc : Chain D N (interval n h) h (2^(n+1)*h) F := by
    rw [hf]
    exact (g.ports.markings g.data g.fits).chain b he
  refine ⟨_,(hc.estimates (N+r) (by omega)).tight ht,?_⟩
  rw [hh',read g b he hf (by omega) ht,PrimaryRayTails.translate]
  simp [step,phaseOf,sol,detune,add_comm]

theorem tracks_pair (g : Frame n l m M C δ Y G v h ρ K D R)
    (b : Start B K D ρ N) (hn : 0 < n) (hp : Parabolic (n+1) (plane n (-1)))
    (hi : InjOn (plane n) (ball (-1:ℂ) ρ)) (w : ℂ) (hw : w ∈ parameterAccess (plane n (-1))) :
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∃ A : ℝ,
      h / 2^((2*N+1+M)*(n+1)) ≤ A ∧ A < 2*h ∧ Tracks (n+1) N D w e A := by
  rw [labels g b hn hp hi] at hw
  simp only [mem_insert_iff,mem_singleton_iff] at hw
  rcases hw with rfl|rfl
  · have hh := anchor_bounds g b (Or.inl rfl) rfl
    exact ⟨1,Or.inl rfl,_,hh.1,hh.2,tracked g b (Or.inl rfl) rfl⟩
  have hh := anchor_bounds g b (Or.inr rfl) rfl
  exact ⟨-1,Or.inr rfl,_,hh.1,hh.2,tracked g b (Or.inr rfl) rfl⟩

end LeanLibrary.FlightClock
