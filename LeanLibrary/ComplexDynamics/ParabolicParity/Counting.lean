module

public import LeanLibrary.ComplexDynamics.ParabolicParity.Grid
public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! ParabolicParity — Counting. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicParity

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicParameterPair LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.GapParameters LeanLibrary.RayExceptions
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicParameterLanding
open LeanLibrary.SatelliteSimplicity LeanLibrary.WindowFrontier LeanLibrary.PeriodicDirections

variable {x y u v : ℂ} {w : ℂ} {n : ℕ} {l t : ℝ} {e : ℝ}


open LeanLibrary.Schleicher
variable {q k : ℕ} {c : ℂ}

open LeanLibrary.ExteriorSector LeanLibrary.WindowPullback LeanLibrary.FarAsymptotic
open LeanLibrary.OutsideGap LeanLibrary.PrimaryRayPeriod LeanLibrary.ParabolicRoots

open LeanLibrary.CharacteristicGap

open scoped Classical

def sameTip (c : ℂ) (n : ℕ) (l t : ℝ) :=
  ((grid n l t).filter fun a => ParameterLands (pt n a) c).image (pt n)

theorem tip_iff (hn : 0 < n) :
    u ∈ sameTip c n l t ↔ u ∈ direction '' Ioc l t ∧
      ParameterLands u c ∧ squareIter n u = u := by
  constructor
  · intro hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ha
    exact ⟨⟨_,(has hn _).mp h₁,rfl⟩,h₂,returns hn a⟩
  rintro ⟨⟨s,hs,rfl⟩,hl,he⟩
  obtain ⟨j,hj⟩ := (grid_eq _ _).mp he
  have hh : (j:ℝ)/den n = s := (div_eq_iff (den_pos hn).ne').mpr (by rw [mul_comm];exact hj.symm)
  have he' : pt n j = direction s := by rw [pt,hh]
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
    ⟨(has hn j).mpr (by rwa [hh]),by rwa [he']⟩,he'⟩

theorem same_grid (hc : Parabolic q c) (hn : 0 < n) :
    sameTip c (q+n) l t = sameTip c n l t := by
  have hit {j : ℕ} (hj : 0 < j) {s : ℝ} (hl : ParameterLands (direction s) c)
      (he : squareIter j (direction s) = direction s) :
      squareIter q (direction s) = direction s := by
    have hu : direction s ∈ parameterAccess c :=
      ⟨hl,j,hj,direction_norm _,he⟩
    rw [grid_all_periods hc] at hu
    exact ((mem_grid_fiber (parabolic_positive hc)).mp hu).1.2
  ext u
  rw [tip_iff (by omega : 0 < q+n),tip_iff hn]
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,hl,he⟩
    have ht := hit (by omega) hl he
    rw [square_comp,ht] at he
    exact ⟨mem_image_of_mem direction hs,hl,he⟩
  · rintro ⟨⟨s,hs,rfl⟩,hl,he⟩
    exact ⟨mem_image_of_mem direction hs,hl,by rw [square_comp,hit hn hl he,he]⟩

theorem count (hl : 0 ≤ l) (ht : t < 1) (hlt : l ≤ t)
    (hx : Touch c l) (hy : Touch c t) (hn : 0 < n) :
    Even (⌊den n*t⌋ - ⌊den n*l⌋ - ((sameTip c n l t).card:ℤ)) := by
  let J := (grid n l t).filter fun a => ¬ ParameterLands (pt n a) c
  have hh := outside_even hl ht hx hy hn J (fun _ => Finset.mem_filter)
  have he : (sameTip c n l t).card + J.card = (grid n l t).card := by
    unfold sameTip
    rw [Finset.card_image_of_injOn ((injective hl ht hn).mono
      (show (↑((grid n l t).filter fun a => ParameterLands (pt n a) c) : Set ℤ)
        ⊆ grid n l t from fun a ha => (Finset.mem_filter.mp ha).1))]
    exact Finset.card_filter_add_card_filter_not _
  have he' := congrArg (Nat.cast (R := ℤ)) he
  rw [Nat.cast_add,grid,Int.card_Ioc,Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_left hlt (den_pos hn).le))),add_comm] at he'
  rw [← he',add_sub_cancel_right]
  exact_mod_cast hh

end LeanLibrary.ParabolicParity
