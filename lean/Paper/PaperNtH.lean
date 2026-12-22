import PaperFormProof
import PaperNTs

/-!
# The sums of the rows of the form of the unit lattice: `RowH`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open FoP LhP NewLeanP5 in
/-- **B2.** The sums of the rows of the form of the unit lattice are bounded (the setting is that of `formH`). -/
theorem rowH [LamR] : RowH := by
  intro δ Mc gM k hδ hMc hg hg1 F1 F3 hol
  obtain ⟨C₄, hC₄, hdat⟩ := datB_ex hδ hMc hg hg1 k
  obtain ⟨Ce, cs, hCe, hcs, hcs2, hloc⟩ := engLoc δ Mc gM k hδ hMc hg hg1 F1
  have hCm := k.Cm_le
  have hc2 := k.c₂_pos
  have hCm0 : 0 < k.Cm := by linarith
  have hC40 : 0 < C₄ := by linarith
  refine ⟨1, one_pos, fun A hA e1 e2 e3 e4 _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ?_⟩⟩⟩
  have hw : 0 < min k.c₂ (min (cs / k.Cm) (min (1 / (100 * (C₄ * k.Cm))) (1 / 20))) := lt_min hc2 (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  generalize hwd : min k.c₂ (min (cs / k.Cm) (min (1 / (100 * (C₄ * k.Cm))) (1 / 20))) = w at hw
  have w1 : w ≤ k.c₂ := by rw [← hwd]; exact min_le_left _ _
  have w2 : k.Cm * w ≤ cs := by
    have h : w ≤ cs / k.Cm := by rw [← hwd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCm0] at h; linarith
  have w3 : C₄ * (k.Cm * w) ≤ 1 / 100 := by
    have h : w ≤ 1 / (100 * (C₄ * k.Cm)) := by rw [← hwd]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have w4 : w ≤ 1 / 20 := by rw [← hwd]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨w / 2, by positivity, fun δ₀ hd0 hd1 => ?_⟩
  set t₀ : ℝ := δ₀ / 3 with ht
  have ht0 : 0 < t₀ := by positivity
  have hS := ToP.Ssh_nonneg (gM / 4)
  set C₁ : ℝ := 4 * (128 * Ce / t₀ ^ 2) * Real.exp gM * ToP.Ssh (gM / 4) with hC₁
  have hC10 : 0 ≤ C₁ := by positivity
  set c : ℝ := lamLo * δ₀ ^ 2 / 150 with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := max C₁ (max (C₁ * (4 * ToP.Ssh (gM / 4))) c) with hC
  obtain ⟨ν₁, K₁, hν₁, hK₁, hCT⟩ := ctG (c := c) (C := C) (ν₀ := gM / 4) 4 hc0 ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  refine ⟨max 1 (max C (max (K₁ / c) (3 / ν₁))), le_max_left _ _, fun Ct hCt a b _ _ => ⟨-Real.log (t₀ / 16), fun M κ _ g P hP hx hl => ?_⟩⟩
  have q0 := (le_max_right _ _).trans hCt
  have q1 : C ≤ Ct := (le_max_left _ _).trans q0
  have q2 : K₁ / c ≤ Ct := ((le_max_left _ _).trans (le_max_right _ _)).trans q0
  have q3 : 3 / ν₁ ≤ Ct := ((le_max_right _ _).trans (le_max_right _ _)).trans q0
  have he := hP.e_pos
  have hxp := hP.x_pos
  have hee : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have hx' : P.p.x₀ * 5 ^ (g.N - 0) = δ₀ := hx
  have hsm : P.p.eh 0 ≤ t₀ / 16 := by
    rw [ScP.eh_exp hP 0, ← Real.exp_log (show 0 < t₀ / 16 by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  have hRe : P.p.eh 0 * (t₀ / P.p.eh 0) = t₀ := mul_div_cancel₀ _ hee.ne'
  have hsum : δ₀ + t₀ ≤ w := by rw [ht]; linarith
  have E1 : P.p.δ = δ := hP.hδ.trans e1
  have E2 : P.p.Mc = Mc := hP.hMc.trans e2
  have E3 : P.p.c₀ = k.c₀ := by rw [← e4]; exact hP.hc₀
  have E4 : 2 * k.M₁ ∣ M := by rw [← e4]; exact hP.div
  have hδw : δ₀ ≤ w := by linarith
  have hB : ShQ.Ba P.p k gM 0 :=
    { hδ := by rw [E1]; exact hδ
      hMc := by rw [E2]; exact hMc
      hg := hg
      hg1 := hg1
      F1 := by rw [E1, E2]; exact F1
      hol := by rw [E1, E2]; exact hol
      hc₀ := E3
      div := E4
      hi := Nat.zero_le _
      hx := hxp.le
      hx' := by rw [hx']; exact hδw.trans w1 }
  have hwcs : w ≤ cs := le_trans (le_mul_of_one_le_left hw.le hCm) w2
  have H : Hy P.p k gM cs Ce C₄ (t₀ / P.p.eh 0) :=
    { B := hB
      hE := hloc cs hcs le_rfl M g.N 0 E4 (Nat.zero_le _) P.p E1 E2 E3 hxp.le (by rw [hx']; exact hδw.trans hwcs)
      he := he
      hx := hxp
      Ce0 := by linarith
      R0 := by positivity
      t1 := by rw [hx', hRe]; exact hsum.trans w1
      t2 := by rw [hx', hRe]; exact (mul_le_mul_of_nonneg_left hsum hCm0.le).trans w2
      C1 := hC₄
      D := hdat M g.N P.p E1 E2 hxp.le (by rw [hx']; exact hδw.trans w1)
      t3 := by rw [hx', hRe]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hCm0.le) hC40.le).trans w3
      x1 := by rw [hx]; exact hδw.trans w4
      R1 := by rw [hx, ht]; exact le_of_eq (by field_simp) }
  have hR : 16 ≤ t₀ / P.p.eh 0 := by rw [le_div_iff₀ hee]; linarith
  intro u
  have hCeb : Ceb P gM Ce (t₀ / P.p.eh 0) = C₁ := by unfold Ceb; rw [Cq_num he ht0]
  have h1 : ∀ v, |P.HsF u v| ≤ C₁ * Real.exp (-(gM / 4) * (dT (own u) (own v) : ℝ)) := fun v => by rw [← hCeb]; exact ent H hR u v
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [← mul_sum]
  have h2 := ToP.labels (MiP.cubesT (n := M)) (cb := (own : A0Var M → Cube M)) (n₀ := 4) (fun q => own_card' q) (show 0 < gM / 4 by positivity) (own u)
  refine (mul_le_mul_of_nonneg_left (show _ ≤ 4 * ToP.Ssh (gM / 4) by exact_mod_cast h2) hC10).trans ?_
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans q1

end

end PaperLean

#print axioms PaperLean.rowH
