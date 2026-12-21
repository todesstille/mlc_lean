module

public import LeanLibrary.ComplexDynamics.ClosedWindowDigits.Endpoint

/-! ClosedWindowDigits — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ClosedWindowDigits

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

open LeanLibrary.DeepRayWindows

def value (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) {n : ℕ} (w : Fin n → Bool) (s t : ℝ) :=
  rail L (pullWord a b m w s) (shoulderLevel (m+1)^n*t)

theorem value_cont (hl : ChordLog E L) (a b : ℝ) (m : ℕ) (w : Fin n → Bool) (B : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => value L a b m w z.1 z.2) (Icc a b ×ˢ Ioc 0 B) := by
  apply (lifted_cont hl).comp
    (f:=fun z : ℝ × ℝ => loc (shoulderLevel (m+1)^n*z.2) (pullWord a b m w z.1))
  · have hh := word_continuous a b m w
    unfold loc
    fun_prop
  · intro z hz
    change 0 < (loc _ _).re
    rw [loc_re]
    exact mul_pos (pow_pos (shoulder_pos _) n) hz.2.1

theorem value_cons (L : ℂ × ℂ → ℂ) (a b : ℝ) (m : ℕ) (w : Fin n → Bool) (i : Bool)
    (s t : ℝ) :
    value L a b m (n:=n+1) (Fin.cons i w) s t =
      rail L (pullAngle a b m i (pullWord a b m w s)) (shoulderLevel (m+1)^(n+1)*t) := by
  simp only [value,pullWord,Fin.cons_zero,Fin.cons_succ]

theorem left_exact (h : Data c e a b m x y r U D V H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) p)
    (w : Fin n → Bool) (i : Bool) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 2*value L a b m (n:=n+1) (Fin.cons i w) a t =
      value L a b m w a t + (p+digit i:ℝ)*I := by
  obtain ⟨z,hz,h₀,he⟩ := address h hl hb w
  have hw := word_maps h.wake w (left_mem_Icc.mpr hb.lower.le)
  have hh := (hb.decode hl h.direct hw (Ico_subset_Icc_self hz) h₀
    (fun he => (hz.2.ne he).elim) he (left_step h hl w i)).2
  filter_upwards [(scale (pow_pos (shoulder_pos (m+1)) n)).eventually hh] with t ht
  rw [value_cons,pow_succ' _ n,mul_assoc]
  rwa [child_eq] at ht

theorem uniform (h : Data c e a b m x y r U D V H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) p)
    (hB : 0 < B) :
    ∀ᶠ n in atTop, ∀ w : Fin n → Bool, ∀ i : Bool, ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B,
      2*value L a b m (n:=n+1) (Fin.cons i w) s t =
        value L a b m w s t + (p+digit i:ℝ)*I := by
  filter_upwards [DeepRayWindows.uniform h hl hB.le] with n hn
  intro w i
  obtain ⟨u,hu,hu'⟩ := ((left_exact h hl hb w i).and
    (show ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Ioc 0 B from Ioc_mem_nhdsGT hB)).exists
  have ht := RayScalingEnds.same
    (isPreconnected_Icc.prod isPreconnected_Ioc)
    (show (a,u) ∈ Icc a b ×ˢ Ioc 0 B from ⟨left_mem_Icc.mpr hb.lower.le,hu'⟩)
    ((value_cont hl a b m (n:=n+1) (Fin.cons i w) B).const_mul 2)
    ((value_cont hl a b m w B).add (continuousOn_const (c:=(p+digit i:ℝ)*I))) (by
      intro z hz
      simp only [wire_double,value_cons]
      rw [hn w i z.1 hz.1 z.2 hz.2]
      apply wire_diff.mpr
      refine ⟨-(p+if i then 1 else 0),?_⟩
      cases i <;> simp [digit,value]; ring) hu
  exact fun s hs t ht' => ht (show (s,t) ∈ _ from ⟨hs,ht'⟩)

end LeanLibrary.ClosedWindowDigits
