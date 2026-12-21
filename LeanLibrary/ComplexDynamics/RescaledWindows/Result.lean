module

public import LeanLibrary.ComplexDynamics.RescaledWindows.Profiles

/-! RescaledWindows — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RescaledWindows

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

open LeanLibrary.ClosedWindowDigits

/-- Deep windows have just finitely many distinct profiles on a fixed
bounded height range, including the complete angular endpoints. -/
theorem finite (h : Data c e a b m x y r U D V H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) p)
    (hB : 0 < B) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ w : Fin n → Bool, ∃ d : Fin k → Bool,
      ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 B, profile L a b m p w s t = profile L a b m p d s t := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (stable h hl hb hB)
  refine ⟨k,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun w => ⟨w,fun _ _ _ _ => rfl⟩
  | succ n hn ih =>
    intro w
    obtain ⟨d,hd⟩ := ih (Fin.tail w)
    refine ⟨d,fun s hs t ht => ?_⟩
    have he := hk n hn (Fin.tail w) (w 0) s hs t ht
    rw [Fin.cons_self_tail] at he
    exact he.trans (hd s hs t ht)

theorem compact (h : Data c e a b m x y r U D V H)
    (hl : ChordLog (diskTransfer c e H) L) (hb : Base L a b (shoulderLevel (m+1)) p)
    {A : ℝ} (hA : 0 < A) (hB : A ≤ B) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ half ∧
      ∀ᶠ n in atTop, ∀ w : Fin n → Bool, ∀ s ∈ Icc a b, ∀ t ∈ Icc A B,
        profile L a b m p w s t ∈ K := by
  obtain ⟨k,hk⟩ := finite h hl hb (hA.trans_le hB)
  let W := Icc a b ×ˢ Icc A B
  have hw : W ⊆ Icc a b ×ˢ Ioc 0 B :=
    fun z hz => ⟨hz.1,hA.trans_le hz.2.1,hz.2.2⟩
  let Q (d : Fin k → Bool) := fun z : ℝ × ℝ => profile L a b m p d z.1 z.2
  refine ⟨⋃ d ∈ (univ : Set (Fin k → Bool)), Q d '' W,
    (finite_univ).isCompact_biUnion (fun d _ =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((profile_cont hl a b m p d B).mono hw)),?_,?_⟩
  · intro z hz
    obtain ⟨d,hd⟩ := mem_iUnion.mp hz
    obtain ⟨_,⟨u,hu,rfl⟩⟩ := mem_iUnion.mp hd
    exact profile_pos h.direct hl _ _ _ _ _ _ (hw hu).2.1
  filter_upwards [eventually_ge_atTop k] with n hn
  intro w s hs t ht
  obtain ⟨d,hd⟩ := hk n hn w
  rw [hd s hs t ⟨hA.trans_le ht.1,ht.2⟩]
  exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨mem_univ _,⟨(s,t),⟨hs,ht⟩,rfl⟩⟩⟩

end LeanLibrary.RescaledWindows
