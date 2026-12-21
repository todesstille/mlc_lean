module

public import LeanLibrary.ComplexDynamics.RepellingAccess.Lobe

/-! RepellingAccess — Uniform. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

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

open LeanLibrary.HornAttraction

variable (P : Access) {s : ℝ}

theorem Access.advance_iterated (hs : P.cut ≤ s) (hz : z ∈ P.lobe s) (n : ℕ) :
    P.f^[n] z ∈ P.lobe (s + n/2) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ,add_div,← add_assoc]
    exact P.advance (le_trans hs (le_add_of_nonneg_right (by positivity))) ih

theorem Access.convergence (hs : P.cut ≤ s) :
    TendstoUniformlyOn (fun n : ℕ => P.f^[n]) (fun _ => 0) atTop (P.lobe s) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(‖P.a‖/ε - s))
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have hc : ‖P.a‖/ε < ‖P.a / P.f^[n] z‖ := by
    refine lt_of_lt_of_le (lt_trans ?_ (show s + n/2 < (P.a / P.f^[n] z).re from
      P.advance_iterated hs hz n)) (re_le_norm _)
    linarith [show (N:ℝ) ≤ n by exact_mod_cast hn]
  rw [norm_div] at hc
  rw [dist_zero_left]
  exact lt_of_not_ge fun hn =>
    (not_lt_of_ge (div_le_div_of_nonneg_left (norm_nonneg _) hε hn)) hc

/-- Different points may follow different backward branches until first entering
the local inverse disk. Only eventual uniform smallness and one compact bound matter. -/
theorem Access.entry {K : ℕ → Set ℂ} (hK : ∀ n, IsCompact (K n))
    (hne : ∀ n, 0 ∉ K n) (hrev : ∀ n, MapsTo full (K (n+1)) (K n))
    (ht : ∀ᶠ n in atTop, K n ⊆ ball 0 P.r) (s : ℝ) :
    ∀ᶠ n in atTop, K n ⊆ P.lobe s := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  have hb : ∃ c : ℝ, ∀ z ∈ K m, c ≤ (P.a/z).re := by
    by_cases h : (K m).Nonempty
    · have hcont : ContinuousOn (fun z => (P.a/z).re) (K m) :=
        continuous_re.comp_continuousOn (continuousOn_const.div continuousOn_id
          (fun z hz e => hne m (e ▸ hz)))
      obtain ⟨u,hu,hl⟩ := (hK m).exists_isMinOn h hcont
      exact ⟨_,fun _ hz => hl hz⟩
    · exact ⟨0,fun _ hz => (h ⟨_,hz⟩).elim⟩
  obtain ⟨c,hc⟩ := hb
  have he (n : ℕ) : ∀ z ∈ K (m+n), c + n/2 ≤ (P.a/z).re := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro z hz
      have hh := ih (full z) (hrev _ hz)
      have hd := P.drift z (hm _ (by omega) hz) (fun e => hne _ (e ▸ hz))
      rw [Nat.cast_succ]
      linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(s-c))
  filter_upwards [eventually_ge_atTop (m+N)] with j hj z hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
  change s < (P.a/z).re
  linarith [he n z hz,show (N:ℝ) ≤ n by exact_mod_cast (show N ≤ n by omega)]

end LeanLibrary.RepellingAccess
