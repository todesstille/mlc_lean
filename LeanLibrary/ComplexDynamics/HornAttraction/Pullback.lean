module

public import LeanLibrary.ComplexDynamics.HornAttraction.Germ

/-! HornAttraction — Pullback. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornAttraction

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

/-- The extra value zero makes escape from the natural domain permanent. -/
def full := projected.indicator renorm

theorem agrees (hz : z ∈ projected) : full =ᶠ[𝓝 z] renorm :=
  (projected_open.eventually_mem hz).mono fun _ h => indicator_of_mem h _

theorem full_zero : full 0 = 0 :=
  ((agrees (Or.inl rfl)).self_of_nhds).trans renorm_zero

theorem valid (hz : full z ≠ 0) : z ∈ projected := by
  by_contra hn
  exact hz (indicator_of_notMem hn _)

theorem nonzero_input (hz : full z ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact hz full_zero

theorem iterate_zero (n : ℕ) : full^[n] 0 = 0 :=
  IsFixedPt.iterate full_zero n

theorem branch (hz : full z ∈ regular_values) :
    AnalyticAt ℂ full z ∧ deriv full z ≠ 0 := by
  have ht := valid hz.1
  have he := agrees ht
  refine ⟨(projected_analytic _ ht).congr he.symm,fun hd => hz.2 ?_⟩
  rw [he.deriv_eq] at hd
  exact he.self_of_nhds.trans (only_value ht hd)

def avoidsMark (S : Set ℂ) := 0 ∉ S ∧ ∀ n : ℕ, full^[n] 1 ∉ S

theorem free_after (hs : avoidsMark S) (hx : full^[n] x ∈ S) : x ∈ regular_values := by
  constructor
  · intro h
    rw [h,iterate_zero] at hx
    exact hs.1 hx
  · intro h
    rw [h] at hx
    exact hs.2 _ hx

theorem unramified (hs : avoidsMark S) (hx : full^[n] x ∈ S) :
    AnalyticAt ℂ (full^[n]) x ∧ deriv (full^[n]) x ≠ 0 := by
  induction n generalizing x with
  | zero => simp [analyticAt_id]
  | succ n ih =>
    rw [iterate_succ_apply] at hx
    obtain ⟨ha,hb⟩ := branch (free_after hs hx)
    obtain ⟨hc,hd⟩ := ih hx
    rw [iterate_succ]
    exact ⟨hc.comp ha,by rw [deriv_comp _ hc.differentiableAt ha.differentiableAt]
                         exact mul_ne_zero hd hb⟩

theorem pullback (hs : avoidsMark S) (ho : IsOpen U) (hc : Convex ℝ U)
    (hg : AnalyticOnNhd ℂ g U) (hm : MapsTo g U S)
    (hx : x ∈ U) (he : full^[n] a = g x) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧ h x = a ∧
      ∀ z ∈ U, full^[n] (h z) = g z := by
  induction n generalizing a with
  | zero => exact ⟨g,hg,he.symm,fun _ _ => rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply] at he
    obtain ⟨H,hH,hi,hh⟩ := ih he
    have hu : MapsTo H U regular_values := fun z hz => free_after hs
      (show full^[n] (H z) ∈ S by rw [hh z hz]; exact hm hz)
    have ht : a ∈ projected := valid (by rw [← hi]; exact (hu hx).1)
    have hp : renorm a = H x := (agrees ht).self_of_nhds.symm.trans hi.symm
    obtain ⟨G,hG,hg,hg',hg''⟩ := lift_projected ho hc hH hu hx ht hp
    refine ⟨G,hG,hg,fun z hz => ?_⟩
    rw [iterate_succ_apply,(agrees (Or.inr (hg' hz))).self_of_nhds,hg'' z hz,hh z hz]

end LeanLibrary.HornAttraction
