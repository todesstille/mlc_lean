module

public import LeanLibrary.ComplexDynamics.Schleicher.CopyContinuum

/-! Every prescribed attachment is realized, with a dyadic exterior witness. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.Tuning LeanLibrary.ExternalEscape LeanLibrary.ClosedWake
open LeanLibrary.CharacteristicGap LeanLibrary.Tuning.Root LeanLibrary.SectorCoordinates
open LeanLibrary.RationalLanding LeanLibrary.WindowFrontier

variable {x y z u r s : ℂ} {B : Set ℂ}
variable {P Q : Root} {a b d : ℂ} {n : ℕ}
variable {l t q p : ℝ}

private theorem dyadic_between (hh : l < q) :
    ∃ t ∈ Ioo l q, ∃ n : ℕ, squareIter n (direction t) = 1 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(q-l)) (by norm_num : (1:ℝ) < 2)
  have he := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  let k := ⌊(2:ℝ)^n*l⌋ + 1
  have hp : (0:ℝ) < 2^n := by positivity
  refine ⟨(k:ℝ)/2^n,⟨(lt_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩,n,?_⟩
  · rw [mul_comm]
    simp [k]
  · simp only [k,Int.cast_add,Int.cast_one]
    linarith [Int.floor_le ((2:ℝ)^n*l)]
  rw [← angle_power,angleAfter,mul_div_cancel₀ _ hp.ne',direction_integer]

theorem dyadic_sample (hh : l < q) (hs : q < l+1) :
    ∃ t ∈ Ioo l q, ∃ x ∈ dyadicTips, TipAngle x (direction t) := by
  obtain ⟨p,hp,hq⟩ := exists_between hh
  obtain ⟨a,ha,na,hna⟩ := dyadic_between hp
  obtain ⟨b,hb,nb,hnb⟩ := dyadic_between hq
  have hd : direction a ≠ direction b :=
    arc_end_distinct (ha.2.trans hb.1) (by linarith [ha.1,hb.2])
  have aux {t : ℝ} {n : ℕ} (ht : t ∈ Ioo l q) (ht' : direction t ≠ 1)
      (hk : squareIter n (direction t) = 1) :
      ∃ s ∈ Ioo l q, ∃ x ∈ dyadicTips, TipAngle x (direction s) := by
    obtain ⟨x,hx,_⟩ := dyadic_lands (direction_norm _) ht' hk
    exact ⟨t,ht,x,⟨_,direction_norm _,ht',⟨_,hk⟩,hx⟩,direction_norm _,⟨_,hk⟩,hx⟩
  by_cases hn : direction a = 1
  · exact aux ⟨hp.trans hb.1,hb.2⟩ (fun e => hd (hn.trans e.symm)) hnb
  exact aux ⟨ha.1,ha.2.trans hq⟩ hn hna

theorem dyadic_off_copy (hp : P ≠ cusp) (hx : x ∈ dyadicTips) : x ∈ mandelbrotSet \ P.locus := by
  obtain ⟨u,hu,hn,⟨n,hd⟩,hl⟩ := hx
  have hm := tip_member hu hl
  obtain ⟨Q,g,hi,hb⟩ := isolate_dyadic (frame hp).wake hu hn hd
  refine ⟨hm,fun hc => ?_⟩
  obtain ⟨he,hs⟩ := hb _ ((P.locus_eq (frame hp).wake).subset hc)
  have ht := gap_lands_in_wake (frame g).wake hm hl hi
  rw [wake_formula (frame g).wake] at ht
  exact hs (ht.resolve_left he).2

/-- Both sides of the given pair have dyadic witnesses. -/
theorem RationalWall.samples (h : RationalWall r B) (hp : P ≠ cusp) (hr : r ∈ P.locus) :
    ∃ x ∈ dyadicTips, ∃ y ∈ dyadicTips, y ∉ connectedComponentIn Bᶜ x := by
  obtain ⟨a,b,hn,ha,hb,rfl⟩ := h
  obtain ⟨q,hq,he⟩ := lift_angle (b:ℝ) a
  have hh := hq.1.lt_of_ne (by rintro h; exact hn (h ▸ he))
  obtain ⟨l,hl,x,hx,hlx⟩ := dyadic_sample hh hq.2
  obtain ⟨t,ht,y,hy,hty⟩ := dyadic_sample hq.2 (by linarith)
  refine ⟨x,hx,y,hy,?_⟩
  rw [← he] at hb ⊢
  exact arc_separation ha hb hq.2 ⟨l,hl,rfl⟩ hlx.2.2
    (fun e => (dyadic_off_copy hp hx).2 (e.symm ▸ hr))
    (direction_norm _) hty.2.2 (fun e => (dyadic_off_copy hp hy).2 (e.symm ▸ hr))
    (complement_gap ht.1.le ht.2.le)

/-- No canonical choice of the rational pair is required here. -/
theorem RationalWall.witness (h : RationalWall r B) (hp : P ≠ cusp) (hr : r ∈ P.locus)
    (hc : IsPreconnected (P.locus \ {r})) :
    ∃ x ∈ dyadicTips, CutsOff P.locus r B x := by
  obtain ⟨x,hx,y,hy,hn⟩ := h.samples hp hr
  have off : P.locus \ {r} ⊆ Bᶜ := fun _ hz => h.off (P.locus_subset hz.1) hz.2
  have aux {a : ℂ} (ha : a ∈ dyadicTips) (hs : ¬ CutsOff P.locus r B a) :
      P.locus \ {r} ⊆ connectedComponentIn Bᶜ a := by
    have hm := dyadic_off_copy hp ha
    by_contra ht
    apply hs
    refine ⟨h.off hm.1 (fun e => hm.2 (e.symm ▸ hr)),fun z hz hne => ⟨off ⟨hz,hne⟩,?_⟩⟩
    intro he
    apply ht
    rw [connectedComponentIn_eq he]
    exact hc.subset_connectedComponentIn ⟨hz,hne⟩ off
  by_cases hs : CutsOff P.locus r B x
  · exact ⟨x,hx,hs⟩
  refine ⟨y,hy,?_⟩
  by_contra ht
  have hm := dyadic_off_copy hp hy
  apply hn
  by_cases he : (P.locus \ {r}).Nonempty
  · obtain ⟨z,hz⟩ := he
    rw [connectedComponentIn_eq (aux hx hs hz),← connectedComponentIn_eq (aux hy ht hz)]
    exact mem_connectedComponentIn (h.off hm.1 (fun e => hm.2 (e.symm ▸ hr)))
  exact (ht ⟨h.off hm.1 (fun e => hm.2 (e.symm ▸ hr)),
    fun z hz hne => (he ⟨z,hz,hne⟩).elim⟩).elim

/-- The list of contacts is exact. Each listed value occurs for a
component containing a nonzero dyadic landing point. -/
theorem realized_tips (hp : P ≠ cusp) :
    r ∈ tunedTips P ↔
      ∃ x ∈ dyadicTips, closure (connectedComponentIn (mandelbrotSet \ P.locus) x) ∩
        P.locus = {r} := by
  constructor
  · intro ht
    obtain ⟨B,hb,hs⟩ := attachment_wall hp ht
    have hr := tunedTips_subset P ht
    obtain ⟨d,hd,rfl⟩ := ht
    obtain ⟨x,hx,hc⟩ := hb.witness hp hr (copy_minus_tip P d hd).2
    have he := dyadic_off_copy hp hx
    exact ⟨x,hx,(hs x he.1 he.2).mp hc⟩
  rintro ⟨x,hx,he⟩
  have hm := dyadic_off_copy hp hx
  obtain ⟨d,⟨hd,hc,_⟩,_⟩ := decoration_component P hm.1 hm.2
  exact ⟨d,hd,singleton_eq_singleton_iff.mp (hc.symm.trans he)⟩

/-- An intrinsic test using only a rational pair and the topology of
the copy at its landing point. -/
theorem tip_iff_wall (hp : P ≠ cusp) (hr : r ∈ P.locus) :
    r ∈ tunedTips P ↔ IsConnected (P.locus \ {r}) ∧ ∃ B, RationalWall r B := by
  constructor
  · intro ht
    obtain ⟨B,hb,_⟩ := attachment_wall hp ht
    obtain ⟨d,hd,rfl⟩ := ht
    exact ⟨copy_minus_tip P d hd,B,hb⟩
  rintro ⟨hc,B,hb⟩
  obtain ⟨x,hx,hs⟩ := hb.witness hp hr hc.2
  have he := dyadic_off_copy hp hx
  exact (realized_tips hp).mpr ⟨x,hx,hb.unique_contact hr he.1 he.2 hs⟩

end LeanLibrary.Schleicher
