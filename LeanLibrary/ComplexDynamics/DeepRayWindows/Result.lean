module

public import LeanLibrary.ComplexDynamics.DeepRayWindows.Trapping

/-! DeepRayWindows — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DeepRayWindows

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ}

open LeanLibrary.RayScalingEnds
open LeanLibrary.RationalLanding
variable {p q : ℤ} {s : ℝ}

open LeanLibrary.BinaryRayOrder
open LeanLibrary.MilnorGeometry LeanLibrary.Surgery LeanLibrary.TrappedReturn
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.RationalLanding LeanLibrary.FourRayReturn
open LeanLibrary.ExternalEscape LeanLibrary.ReturnLocus LeanLibrary.WakeBoundary
open LeanLibrary.PolygonCorrespondence
variable {c e x y r : ℂ} {m n : ℕ} {U D V : Set ℂ} {H : ℂ ≃ₜ ℂ}
open LeanLibrary.MarkedWake LeanLibrary.ExternalApproximants

open LeanLibrary.PhysicalRayClocks
open LeanLibrary.ExternalPotential LeanLibrary.SectorTruncation LeanLibrary.ConnectedSublevel
variable {J₀ : Set ℂ} {B : ℝ} {k : ℕ}

variable (h : Data c e a b m x y r U D V H)
include h

theorem in_window (i : Bool) (hs : s ∈ Icc a b) (ht : 0 < t) :
    ray c (pullAngle a b m i s) t ∈ closure U := by
  rw [ray_eq]
  refine window_ray_closure h.geometry ?_ (by positivity)
  have he : direction (pullAngle a b m i s) ∈ digitArc a b m i :=
    ⟨_,⟨s,hs,rfl⟩,rfl⟩
  cases i
  · exact Or.inl he
  · exact Or.inr he

theorem visits (w : Fin n → Bool) (hs : s ∈ Icc a b) (ht : 0 < t) :
    ∀ j < n, ((quadraticMap c)^[m+1])^[j]
      (ray c (pullWord a b m w s) (shoulderLevel (m+1)^n*t)) ∈ closure U := by
  induction n with
  | zero => intro j hj;omega
  | succ n ih =>
    let w' := fun i : Fin n => w i.succ
    have hp := shoulder_pos (m+1)
    intro j hj
    rw [pullWord,pow_succ',mul_assoc]
    cases j with
    | zero =>
      exact in_window h _ (word_maps h.wake w' hs) (by positivity)
    | succ j =>
      rw [iterate_succ_apply,h.ray_action _ _ (by positivity)]
      exact ih w' _ (by omega)

theorem deep (hb : 0 ≤ B) (ho : IsOpen J₀) (hj : trapped c (m+1) U ⊆ J₀) :
    ∀ᶠ n in atTop, ∀ w : Fin n → Bool, ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B,
      ray c (pullWord a b m w s) (shoulderLevel (m+1)^n*t) ∈ J₀ := by
  have hp := shoulder_pos (m+1)
  have ht := h.frame.small.trans (show (1:ℝ)/2 < 1 by norm_num)
  filter_upwards [DeepRayWindows.eventual h.source hp ht
    (by positivity : 0 ≤ 2*Real.pi*B) ho hj] with n hn
  intro w s hs t hτ
  refine hn (test_iff.mpr ⟨?_,visits h w hs hτ.1⟩)
  have ht' := hτ.1
  rw [ray_eq,ray_exact_height (chosen_chart h.source) _ (by positivity)]
  exact ⟨by positivity,by rw [mul_left_comm];exact
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ.2 (by positivity)) (by positivity)⟩

theorem uniform (hl : ChordLog (diskTransfer c e H) L) (hb : 0 ≤ B) :
    ∀ᶠ n in atTop, ∀ w : Fin n → Bool, ∀ i : Bool, ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B,
      wire (rail L (pullAngle a b m i (pullWord a b m w s))
        (shoulderLevel (m+1)^(n+1)*t)) ^ 2 =
      wire (rail L (pullWord a b m w s) (shoulderLevel (m+1)^n*t)) := by
  obtain ⟨J,ho,hj,he⟩ := h.chart.topological.conjugates
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (deep h hb ho hj)] with n hn
  intro w i s hs t ht
  have hp := mul_pos (pow_pos (shoulder_pos (m+1)) n) ht.1
  have hh := he _ (hn (Fin.cons i w) s hs t ht)
  simp only [pullWord,Fin.cons_zero,Fin.cons_succ] at hh
  rw [pow_succ' _ n,mul_assoc] at hh ⊢
  exact h.double hl i hp _ hh

end LeanLibrary.DeepRayWindows
