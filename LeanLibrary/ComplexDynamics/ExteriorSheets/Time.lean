module

public import LeanLibrary.ComplexDynamics.ExteriorSheets.Slit

/-! ExteriorSheets — Time. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorSheets

open Complex Function Set Filter Metric Topology
open LeanLibrary.SchlichtDiskBounds
variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {u x y z : ℂ} {r : ℝ}

open LeanLibrary.SchlichtCollapse

open LeanLibrary.MultiplierRegularity LeanLibrary.Surgery
variable {c w y₀ : ℂ} {Y B D : ℂ → ℂ} {m n : ℕ}

open LeanLibrary.RegularPullbacks LeanLibrary.LiftDifferentials LeanLibrary.PeriodExtension LeanLibrary.KoenigsGerms

variable {p : ℕ} {a M : ℂ} {κ V : ℂ → ℂ}

open LeanLibrary.StabilizedBranches

open LeanLibrary.SheetGerms LeanLibrary.PeriodTiles LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.DynamicalRays LeanLibrary.ExternalUniformization LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.ExternalEscape
open LeanLibrary.ExternalPotential LeanLibrary.MandelbrotConnected LeanLibrary.ExteriorWedges
variable {G : ℂ → ℂ} {β : ℂ}

theorem same_time (h : ExteriorChart c G) (hx : x ∈ polygon) (hy : y ∈ polygon)
    (h₁ : Hits c p M V z m (point G x)) (h₂ : Hits c p M V z n (point G y)) :
    m = n ∧ x = y := by
  obtain ⟨l,hx',hy'⟩ := (Filter.Eventually.and h₁ h₂).exists
  have he := unique_time h (m := m+l*p) (n := n+l*p) (u := representative M V l z)
    ⟨x,hx,hx'.symm⟩ ⟨y,hy,hy'.symm⟩
  have hn := Nat.add_right_cancel he
  subst n
  exact ⟨rfl,slit_injective h (in_slit hx) (in_slit hy) (hx'.symm.trans hy')⟩

theorem same_residue (h : ExteriorChart c G) (hx : x ∈ polygon) (hy : y ∈ polygon)
    (hm : m < p) (hn : n < p) {l : ℤ}
    (h₁ : Hits c p M V z m (point G x)) (h₂ : Hits c p M V (z+l*M) n (point G y)) :
    m = n ∧ x = y ∧ l = 0 := by
  have aux {a b k : ℕ} (ha : a < p) (he : a = b+k*p) : k = 0 ∧ a = b := by
    have hh : k = 0 := by
      by_contra hk
      have := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hk)
      omega
    simp [hh] at he
    exact ⟨hh,he⟩
  rcases le_total 0 l with hl | hl
  · have hh : Hits c p M V (z+(l.toNat:ℂ)*M) n (point G y) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hl]
      exact h₂
    obtain ⟨he,hxy⟩ := same_time h hx hy h₁ ((shifts _).mp hh)
    obtain ⟨hk,he'⟩ := aux hm he
    exact ⟨he',hxy,by omega⟩
  · have hh : Hits c p M V (z+l*M+((-l).toNat:ℂ)*M) m (point G x) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -l),Int.cast_neg,
        neg_mul,add_neg_cancel_right]
      exact h₁
    obtain ⟨he,hxy⟩ := same_time h hy hx h₂ ((shifts _).mp hh)
    obtain ⟨hk,he'⟩ := aux hn he
    exact ⟨he'.symm,hxy.symm,by omega⟩

theorem translated (h : Sheet c p M V slit (point G) m B) (j : ℤ) :
    Sheet c p M V slit (point G) m (fun w => B w+j*vertical) :=
  ⟨fun _ hw => (h.analytic _ hw).add analyticAt_const,
    fun _ hw => (turns j).mpr (h.hit _ hw)⟩

theorem common (g : Target c slit (point G))
    (hv : Linear ((quadraticMap c)^[p]) u a κ V) (hm : Complex.exp M = a)
    (h : Sheet c p M V slit (point G) m B) (h' : Sheet c p M V slit (point G) m D)
    (hx : x ∈ slit) (he : B x = D x) :
    EqOn B D slit :=
  agree g (Subset.refl _) slit_convex.isPreconnected hv hm h.analytic.continuousOn
    h'.analytic.continuousOn h.hit h'.hit hx he

end LeanLibrary.ExteriorSheets
