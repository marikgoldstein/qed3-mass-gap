import PaperMini
import PaperEni
import PaperPolyProof
import PaperToolProof
import PaperAvProof

/-!
# Lemma 6.3: proof of `MinAll`, with the holomorphic dependence `MinHol`

The critical equations are written as a fixed point equation `v = L d + Φ (v, d)`: `d` the data, `L` linear, `Φ` with quadratic bounds in the norms of ALL systems of parameters (parts D to H). Lipschitz bounds are not proved by hand: a system with
one more parameter of two values and weight `w` turns the bound of `Φ` into its Lipschitz bound (`MiP.lip`). Then: existence by iteration (`MiP.fixp`, `MiP.disp`), uniqueness and stability (`MiP.stab`), reality by invariance of the closed set
of real configurations, holomorphy by differentiating the fixed point equation (`MiP.hol`). The bound of the data (F3) uses that the block mean of the Laplacian is a sum over the faces (`MiP.tele`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-! # Part A: systems with one more parameter, norms given by functionals, the fixed point for families -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

variable {Q : Type}

/-! ## one more parameter with two values: Lipschitz bounds from bounds -/

def dwn {I : Type} [Fintype I] (T : Finset (Option I)) : Finset I := univ.filter fun i => some i ∈ T
def bw {I : Type} (w : ℝ) (T : Finset (Option I)) : ℝ := if none ∈ T then w else 1
theorem mem_dwn {I : Type} [Fintype I] {T : Finset (Option I)} {i : I} : i ∈ dwn T ↔ some i ∈ T := by simp [dwn]
def upS {I : Type} (T : Finset I) : Finset (Option I) := T.map ⟨some, Option.some_injective I⟩
theorem dwn_upS {I : Type} [Fintype I] (T : Finset I) : dwn (upS T) = T := by ext i; simp [mem_dwn, upS]
theorem bw_upS {I : Type} (w : ℝ) (T : Finset I) : bw w (upS T) = 1 := by simp [bw, upS]
theorem mem_upS {I : Type} {T : Finset I} {i : I} (h : i ∈ T) : some i ∈ upS T := Finset.mem_map.2 ⟨i, h, rfl⟩
theorem bw_ge {I : Type} {w : ℝ} (hw : 1 ≤ w) (T : Finset (Option I)) : 1 ≤ bw w T := by unfold bw; split_ifs <;> linarith

/-- the system with one more parameter, of two values and of weight `w`. -/
def ext (s : Sys Q) (w : ℝ) (hw : 1 ≤ w) : Sys Q where
  I := Option s.I
  fI := inferInstance
  D := fun o => o.elim Bool s.D
  wt := fun q T => s.wt q (dwn T) * bw w T
  wt_empty := fun q => by
    have : dwn (∅ : Finset (Option s.I)) = ∅ := by ext i; simp [mem_dwn]
    rw [this, s.wt_empty]; simp [bw]
  one_le := fun q T => by
    have h1 := s.one_le q (dwn T)
    have h2 := bw_ge hw T
    nlinarith
  wt_mono := fun q S T h => by
    have h0 := s.one_le q (dwn S)
    have h1 := s.wt_mono q (dwn S) (dwn T) (fun i hi => mem_dwn.2 (h (mem_dwn.1 hi)))
    refine mul_le_mul (h1.trans le_rfl) ?_ (zero_le_one.trans (bw_ge hw S)) (by linarith)
    unfold bw
    by_cases hS : none ∈ S
    · simp [hS, h hS]
    · by_cases hT : none ∈ T <;> simp [hS, hT, hw]
  wt_union := fun q S T => by
    have h0 := s.one_le q (dwn S)
    have h0' := s.one_le q (dwn T)
    have h1 := s.wt_union q (dwn S) (dwn T)
    have key : ∀ U : Finset (Option s.I), (∀ o, o ∈ U ↔ o ∈ S ∨ o ∈ T) → s.wt q (dwn U) * bw w U ≤ s.wt q (dwn S) * bw w S * (s.wt q (dwn T) * bw w T) := by
      intro U hU
      have e : dwn U = dwn S ∪ dwn T := by
        ext i; simp [mem_dwn, hU]
      rw [e, mul_mul_mul_comm]
      refine mul_le_mul h1 ?_ (zero_le_one.trans (bw_ge hw _)) (by positivity)
      unfold bw
      by_cases hS : none ∈ S <;> by_cases hT : none ∈ T <;> simp [hS, hT, hU] <;> nlinarith
    exact key _ fun o => @Finset.mem_union _ (_) _ _ _

variable {s : Sys Q} {w : ℝ} {hw : 1 ≤ w}

def res (ω : (ext s w hw).Om) : s.Om := fun i => ω (some i)
def bit (ω : (ext s w hw).Om) : Bool := ω none
def mko (w : ℝ) (hw : 1 ≤ w) (ω : s.Om) (t : Bool) : (ext s w hw).Om := fun o => match o with
  | none => t
  | some i => ω i

theorem res_mko (ω : s.Om) (t : Bool) : res (mko w hw ω t) = ω := rfl
theorem bit_mko (ω : s.Om) (t : Bool) : bit (mko w hw ω t) = t := rfl

theorem ext_wt (q : Q) (T : Finset (Option s.I)) : (ext s w hw).wt q T = s.wt q (dwn T) * bw w T := rfl

theorem ext_lip {d : Q → Q → ℕ} {A γ : ℝ} (h : s.Lip d A γ) : (ext s w hw).Lip d A γ := by
  intro q q' T
  have h1 := h q q' (dwn T)
  have h2 := zero_le_one.trans (bw_ge hw T)
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  rw [mul_assoc] at h3
  exact h3

theorem lift_NB {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : (ext s w hw).NB q (fun ω => F (res ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have h5 : ∀ T ∈ (univ : Finset (Finset s.I)), (ext s w hw).NB q (fun ω => f T (res ω)) (s.wt q T * b T) := by
    intro T _
    have h6 := Sys.NB.of_reads (s := ext s w hw) q (upS T) (F := fun ω => f T (res ω)) (M := b T) (h1 T).1
      (fun ω ω' hω => (h1 T).2 _ _ fun i hi => hω (some i) (mem_upS hi)) (fun ω => h2 T _)
    refine h6.mono (le_of_eq ?_)
    have e3 : (ext s w hw).wt q (upS T) = s.wt q T := (ext_wt q _).trans (by rw [dwn_upS, bw_upS, mul_one])
    exact congrArg (· * b T) e3
  exact ((Sys.NB.sum univ h5).congr fun ω => h3 _).mono h4

theorem bit_NB (q : Q) : (ext s w hw).NB q (fun ω => if bit ω then (1 : ℂ) else 0) w := by
  have h6 := Sys.NB.of_reads (s := ext s w hw) q ({none} : Finset (Option s.I)) (F := fun ω => if bit ω then (1 : ℂ) else 0) (M := 1) zero_le_one
      (fun ω ω' hω => by
        have : bit ω = bit ω' := hω none (Finset.mem_singleton_self _)
        simp only [this]) (fun ω => by split_ifs <;> simp)
  refine h6.mono (le_of_eq ?_)
  have e1 : dwn ({none} : Finset (Option s.I)) = ∅ := by
    ext i; simp [mem_dwn]
  have e2 : bw w ({none} : Finset (Option s.I)) = w := by simp [bw]
  have e3 : (ext s w hw).wt q ({none} : Finset (Option s.I)) = w := (ext_wt q _).trans (by rw [e1, e2, s.wt_empty, one_mul])
  exact (congrArg (· * (1 : ℝ)) e3).trans (mul_one w)

theorem ext_NB {q : Q} {F G : s.Om → ℂ} {A D : ℝ} (hG : s.NB q G A) (hD : s.NB q (fun ω => F ω - G ω) D) :
    (ext s w hw).NB q (fun ω => if bit ω then F (res ω) else G (res ω)) (A + w * D) := by
  refine ((lift_NB hG).add ((bit_NB q).mul (lift_NB hD))).congr fun ω => ?_
  split_ifs <;> ring

theorem ext_diff {q : Q} {Φ : (ext s w hw).Om → ℂ} {B : ℝ} (h : (ext s w hw).NB q Φ B) :
    s.NB q (fun ω => Φ (mko w hw ω true) - Φ (mko w hw ω false)) (2 / w * B) := by
  have hw0 : 0 < w := by linarith
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have h5 : ∀ T ∈ (univ : Finset (Finset (ext s w hw).I)), s.NB q (fun ω => f T (mko w hw ω true) - f T (mko w hw ω false)) (2 / w * ((ext s w hw).wt q T * b T)) := by
    intro T _
    have hw1 : 0 ≤ (ext s w hw).wt q T := zero_le_one.trans ((ext s w hw).one_le q T)
    change Finset (Option s.I) at T
    by_cases hT : none ∈ T
    · have h6 := Sys.NB.of_reads (s := s) q (dwn T) (F := fun ω => f T (mko w hw ω true) - f T (mko w hw ω false)) (M := 2 * b T)
        (by have := (h1 T).1; linarith)
        (fun ω ω' hω => by
          have : ∀ t : Bool, f T (mko w hw ω t) = f T (mko w hw ω' t) := fun t => (h1 T).2 _ _ fun o ho => by
            cases o with
            | none => rfl
            | some i => exact hω i (mem_dwn.2 ho)
          simp only [this]) (fun ω => by
            refine (norm_sub_le _ _).trans ?_
            have := h2 T (mko w hw ω true); have := h2 T (mko w hw ω false); linarith)
      refine h6.mono (le_of_eq ?_)
      have e2 : bw w T = w := by unfold bw; rw [ite_eq_left hT]
      rw [ext_wt, e2]; field_simp
    · have h6 := Sys.NB.const (s := s) q (0 : ℂ)
      rw [norm_zero] at h6
      refine (h6.congr fun ω => ?_).mono (by have := (h1 T).1; positivity)
      rw [sub_eq_zero]
      refine (h1 T).2 _ _ fun o ho => ?_
      cases o with
      | none => exact absurd ho hT
      | some i => rfl
  refine ((Sys.NB.sum univ h5).congr fun ω => ?_).mono ?_
  · rw [h3, h3, Finset.sum_sub_distrib]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ## norms given by linear functionals -/

/-- linear functionals with points and scales. -/
structure Nrm (Q V : Type) [AddCommGroup V] [Module ℂ V] where
  J : Type
  E : J → V →ₗ[ℂ] ℂ
  pos : J → Q
  scl : J → ℝ

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Nrm.N (n : Nrm Q V) (s : Sys Q) (F : s.Om → V) (c : ℝ) : Prop := ∀ j, s.NB (n.pos j) (fun ω => n.E j (F ω)) (c * n.scl j)

theorem Nrm.N.add {n : Nrm Q V} {F G : s.Om → V} {a b : ℝ} (hF : n.N s F a) (hG : n.N s G b) : n.N s (fun ω => F ω + G ω) (a + b) := fun j =>
  (((hF j).add (hG j)).congr fun ω => by rw [map_add]).mono (le_of_eq (by ring))
theorem Nrm.N.sub {n : Nrm Q V} {F G : s.Om → V} {a b : ℝ} (hF : n.N s F a) (hG : n.N s G b) : n.N s (fun ω => F ω - G ω) (a + b) := fun j =>
  (((hF j).sub (hG j)).congr fun ω => by rw [map_sub]).mono (le_of_eq (by ring))
theorem Nrm.N.congr {n : Nrm Q V} {F G : s.Om → V} {a : ℝ} (hF : n.N s F a) (h : ∀ ω, G ω = F ω) : n.N s G a := by
  have : G = F := funext h
  rw [this]; exact hF
theorem Nrm.N.mono {n : Nrm Q V} (hn : ∀ j, 0 ≤ n.scl j) {F : s.Om → V} {a b : ℝ} (hF : n.N s F a) (h : a ≤ b) : n.N s F b := fun j =>
  (hF j).mono (mul_le_mul_of_nonneg_right h (hn j))

/-- **Lipschitz bounds from bounds.** A map with quadratic bounds in the norms of all systems of a class has Lipschitz bounds in the same norms. -/
theorem lip {n : Nrm Q V} {m : Nrm Q W} (hm : ∀ j, 0 ≤ m.scl j) (Φ : V → W) (P : Sys Q → Prop) {C a c₁ : ℝ} (hC : 0 ≤ C)
    (hP : ∀ (s : Sys Q) w hw, P s → P (ext s w hw))
    (hΦ : ∀ s, P s → ∀ (F : s.Om → V) (c : ℝ), a ≤ c → 0 < c → c ≤ c₁ → n.N s F c → m.N s (fun ω => Φ (F ω)) (C * c ^ 2))
    (hs : P s) {F G : s.Om → V} {c d : ℝ} (hc0 : a ≤ c) (hc : 0 < c) (hc1 : 2 * c ≤ c₁) (hd : 0 < d) (hF : n.N s F c) (hG : n.N s G c) (hD : n.N s (fun ω => F ω - G ω) d) :
    m.N s (fun ω => Φ (F ω) - Φ (G ω)) (8 * C * c * d) := by
  by_cases hdc : d ≤ c
  · have hw : 1 ≤ c / d := by rw [le_div_iff₀ hd]; linarith
    have h1 : n.N (ext s (c / d) hw) (fun ω => if bit ω then F (res ω) else G (res ω)) (2 * c) := by
      intro j
      refine ((ext_NB (hG j) (F := fun ω => n.E j (F ω)) (D := d * n.scl j) ((hD j).congr fun ω => by rw [map_sub])).congr fun ω => ?_).mono (le_of_eq ?_)
      · show n.E j (if bit ω then F (res ω) else G (res ω)) = _
        split_ifs <;> rfl
      · field_simp; ring
    have h2 := hΦ _ (hP s (c / d) hw hs) _ (2 * c) (by linarith) (by linarith) hc1 h1
    intro j
    refine ((ext_diff (h2 j)).congr fun ω => ?_).mono (le_of_eq ?_)
    · rw [map_sub]; simp only [bit_mko, res_mko]; rfl
    · field_simp; ring
  · have h1 := (hΦ s hs F c hc0 hc (by linarith) hF).sub (hΦ s hs G c hc0 hc (by linarith) hG)
    refine h1.mono hm ?_
    have : C * c ^ 2 ≤ C * (c * d) := mul_le_mul_of_nonneg_left (by nlinarith) hC
    have : 0 ≤ C * (c * d) := by positivity
    nlinarith

end

/-! ## the fixed point for families -/

theorem half_sum (n : ℕ) : ∑ k ∈ range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]; have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

theorem NB_zero {q : Q} {f : s.Om → ℂ} {b : ℕ → ℝ} (h : ∀ n, s.NB q f (b n)) (hb : Filter.Tendsto b Filter.atTop (nhds 0)) (ω : s.Om) : f ω = 0 := by
  have : ‖f ω‖ ≤ 0 := ge_of_tendsto' hb fun n => (h n).norm_le ω
  simpa using this

theorem fixp {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (n : Nrm Q V) (hn : ∀ j, 0 ≤ n.scl j ∧ n.scl j ≤ 1)
    (hsep : ∀ (v : V) (B : ℝ), 0 ≤ B → (∀ j, ‖n.E j v‖ ≤ B) → ‖v‖ ≤ B) (Ψ : s.Om → V → V) (F0 : s.Om → V) {a r ρ : ℝ} (hρ : 0 < ρ) (har : a + 2 * ρ ≤ r) (h0 : n.N s F0 a)
    (hc : ∀ (F G : s.Om → V) (d : ℝ), 0 < d → n.N s F r → n.N s G r → n.N s (fun ω => F ω - G ω) d → n.N s (fun ω => Ψ ω (F ω) - Ψ ω (G ω)) (d / 2))
    (h1 : n.N s (fun ω => Ψ ω (F0 ω) - F0 ω) ρ) :
    ∃ F : s.Om → V, (∀ ω, Ψ ω (F ω) = F ω) ∧ n.N s (fun ω => F ω - F0 ω) (2 * ρ) ∧ ∀ (S : Set V) (ω : s.Om), IsClosed S → F0 ω ∈ S → (∀ v ∈ S, Ψ ω v ∈ S) → F ω ∈ S := by
  have hn0 : ∀ j, 0 ≤ n.scl j := fun j => (hn j).1
  let u : ℕ → s.Om → V := fun k ω => (Ψ ω)^[k] (F0 ω)
  have us : ∀ k ω, u (k + 1) ω = Ψ ω (u k ω) := fun k ω => Function.iterate_succ_apply' _ _ _
  have key : ∀ k, n.N s (fun ω => u k ω - F0 ω) (ρ * ∑ i ∈ range k, (1 / 2 : ℝ) ^ i) ∧ n.N s (u k) r ∧ n.N s (fun ω => u (k + 1) ω - u k ω) (ρ * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun j => ?_, h0.mono hn0 (by linarith), by simpa [u] using h1⟩
      have := Sys.NB.const (s := s) (n.pos j) (0 : ℂ)
      simpa [u] using this
    | succ k ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have a1 : n.N s (fun ω => u (k + 1) ω - F0 ω) (ρ * ∑ i ∈ range (k + 1), (1 / 2 : ℝ) ^ i) := by
        refine ((i3.add i1).congr fun ω => by abel).mono hn0 (le_of_eq ?_)
        rw [Finset.sum_range_succ]; ring
      have a2 : n.N s (u (k + 1)) r := by
        refine ((a1.add h0).congr fun ω => by abel).mono hn0 ?_
        have := mul_le_mul_of_nonneg_left (half_sum (k + 1)) hρ.le
        linarith
      refine ⟨a1, a2, ?_⟩
      refine ((hc _ _ _ (by positivity) a2 i2 i3).congr fun ω => ?_).mono hn0 (le_of_eq ?_)
      · rw [← us, ← us]
      · rw [pow_succ]; ring
  have cs : ∀ ω, CauchySeq fun k => u k ω := by
    intro ω
    refine cauchySeq_of_le_geometric (1 / 2) ρ (by norm_num) fun k => ?_
    rw [dist_comm, dist_eq_norm]
    refine hsep _ _ (by positivity) fun j => ?_
    refine (((key k).2.2 j).norm_le ω).trans ?_
    exact mul_le_of_le_one_right (by positivity) (hn j).2
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  choose F hF using fun ω => cauchySeq_tendsto_of_complete (cs ω)
  have hE : ∀ j ω, Filter.Tendsto (fun k => n.E j (u k ω)) Filter.atTop (nhds (n.E j (F ω))) := fun j ω =>
    ((LinearMap.continuous_of_finiteDimensional (n.E j)).tendsto _).comp (hF ω)
  have lim1 : ∀ k, n.N s (fun ω => F ω - u k ω) (2 * ρ * (1 / 2) ^ k) := by
    intro k
    have step : ∀ i, n.N s (fun ω => u (k + i) ω - u k ω) (ρ * (1 / 2) ^ k * ∑ i ∈ range i, (1 / 2 : ℝ) ^ i) := by
      intro i
      induction i with
      | zero =>
        intro j
        have := Sys.NB.const (s := s) (n.pos j) (0 : ℂ)
        simpa using this
      | succ i ih =>
        refine (((key (k + i)).2.2.add ih).congr fun ω => ?_).mono hn0 (le_of_eq ?_)
        · rw [← add_assoc]; abel
        · rw [Finset.sum_range_succ, pow_add]; ring
    intro j
    refine ToP.NB_lim (F := fun i ω => n.E j (u (k + i) ω - u k ω)) (B := fun _ => 2 * ρ * (1 / 2) ^ k * n.scl j) (fun i => ?_) (fun ω => ?_) tendsto_const_nhds
    · refine (step i j).mono (mul_le_mul_of_nonneg_right ?_ (hn0 j))
      have := mul_le_mul_of_nonneg_left (half_sum i) (show 0 ≤ ρ * (1 / 2) ^ k by positivity)
      linarith
    · simp only [map_sub]
      refine Filter.Tendsto.sub_const ?_ _
      have := (Filter.tendsto_add_atTop_iff_nat k).2 (hE j ω)
      simpa [add_comm] using this
  have hFr : n.N s F r := by
    refine (((lim1 0).add h0).congr fun ω => ?_).mono hn0 (by simpa using (by linarith : 2 * ρ + a ≤ r))
    show F ω = F ω - F0 ω + F0 ω
    abel
  refine ⟨F, fun ω => ?_, by simpa [u] using lim1 0, fun S ω hS h2 h3 => ?_⟩
  · have hk : ∀ k, n.N s (fun ω => Ψ ω (F ω) - F ω) (4 * ρ * (1 / 2) ^ k) := by
      intro k
      refine (((hc F (u k) _ (by positivity) hFr (key k).2.1 (lim1 k)).sub (lim1 (k + 1))).congr fun ω => ?_).mono hn0 ?_
      · rw [us]; abel
      · rw [pow_succ]; have : 0 < ρ * (1 / 2) ^ k := by positivity
        nlinarith
    have hz : ∀ j, n.E j (Ψ ω (F ω) - F ω) = 0 := fun j => by
      refine NB_zero (s := s) (f := fun ω => n.E j (Ψ ω (F ω) - F ω)) (fun k => hk k j) ?_ ω
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (4 * ρ)).mul_const (n.scl j)
      simpa using this
    have : ‖Ψ ω (F ω) - F ω‖ ≤ 0 := hsep _ _ le_rfl fun j => by rw [hz j, norm_zero]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  · refine hS.mem_of_tendsto (hF ω) (Filter.Eventually.of_forall fun k => ?_)
    induction k with
    | zero => exact h2
    | succ k ih => rw [us]; exact h3 _ ih

end

end MiP
end PaperLean

end

/-! # Part B: geometry of the heights, the averages in closed form -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

/-! ## distances on the torus -/

section
variable {n : ℕ} [NeZero n]

theorem cd_cast {a b : ZMod n} (k : ℤ) (hk : (k : ZMod n) = a - b) : cd a b ≤ k.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have : (a - b).val = m % n := by
      rw [← hk]; simp [ZMod.val_natCast]
    simp only [cd, Int.natAbs_natCast]
    exact (min_le_left _ _).trans (this ▸ Nat.mod_le m n)
  · have hk' : b - a = (m : ZMod n) := by
      rw [← neg_sub, ← hk]; simp
    have : (b - a).val = m % n := by rw [hk', ZMod.val_natCast]
    simp only [cd, Int.natAbs_neg, Int.natAbs_natCast]
    exact (min_le_right _ _).trans (this ▸ Nat.mod_le m n)

theorem cd_ex (a b : ZMod n) : ∃ k : ℤ, (k : ZMod n) = a - b ∧ k.natAbs = cd a b := by
  by_cases h : (a - b).val ≤ (b - a).val
  · refine ⟨((a - b).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Int.natAbs_natCast, cd, min_eq_left h]
  · refine ⟨-((b - a).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, cd, min_eq_right (not_le.1 h).le]

theorem cd_tri (a b c : ZMod n) : cd a c ≤ cd a b + cd b c := by
  obtain ⟨k₁, h₁, e₁⟩ := cd_ex a b
  obtain ⟨k₂, h₂, e₂⟩ := cd_ex b c
  have := cd_cast (a := a) (b := c) (k₁ + k₂) (by push_cast; rw [h₁, h₂]; ring)
  rw [← e₁, ← e₂]
  exact this.trans (Int.natAbs_add_le _ _)

theorem cd_le (x y : Si n) (i : Fin 3) : cd (x i) (y i) ≤ dT x y := Finset.le_sup (f := fun i => cd (x i) (y i)) (Finset.mem_univ i)

theorem dT_tri (x y z : Si n) : dT x z ≤ dT x y + dT y z :=
  Finset.sup_le fun i _ => (cd_tri _ (y i) _).trans (add_le_add (cd_le x y i) (cd_le y z i))

theorem dT_self (x : Si n) : dT x x = 0 := by simp [dT, cd]
theorem dT_comm (x y : Si n) : dT x y = dT y x := by simp [dT, cd, min_comm]

theorem cd_ball (a : ZMod n) (r : ℕ) : (univ.filter fun b : ZMod n => cd a b ≤ r).card ≤ 2 * r + 1 := by
  have hsub : (univ.filter fun b : ZMod n => cd a b ≤ r) ⊆ (Finset.Icc (-(r : ℤ)) r).image (fun k : ℤ => a - (k : ZMod n)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨k, hk, e⟩ := cd_ex a b
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨k, ⟨by omega, by omega⟩, by rw [hk]; ring⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp only [Int.card_Icc]
  omega

theorem cubesT : Cubes (Si n) dT where
  self := dT_self
  symm := dT_comm
  tri := dT_tri
  ball := fun q r => by
    have h : (univ.filter fun q' : Si n => dT q q' ≤ r) ⊆ Fintype.piFinset fun i => univ.filter fun b : ZMod n => cd (q i) b ≤ r := by
      intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i => (cd_le q q' i).trans hq'
    refine (Finset.card_le_card h).trans ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_prod fun i _ => cd_ball (q i) r).trans ?_
    simp

theorem dT_ev (x : Si n) (k : ℕ) (μ : Fin 3) : dT x (x + k • ev n μ) ≤ k := by
  refine Finset.sup_le fun i _ => ?_
  refine (cd_cast (-(k : ℤ) * (if i = μ then 1 else 0)) ?_).trans ?_
  · rw [AvP.add_smul_ev]; split_ifs <;> simp
  · split_ifs <;> simp

theorem dT_ev1 (x : Si n) (μ : Fin 3) : dT x (x + ev n μ) ≤ 1 := by simpa using dT_ev x 1 μ
theorem dT_ev1' (x : Si n) (μ : Fin 3) : dT x (x - ev n μ) ≤ 1 := by
  have := dT_ev1 (x - ev n μ) μ
  rwa [sub_add_cancel, dT_comm] at this

theorem dT_bl (x x' : Si (5 * n)) : dT x x' + 1 ≤ 5 * (dT (bl x) (bl x') + 1) := by
  suffices h : dT x x' ≤ 5 * dT (bl x) (bl x') + 4 by omega
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨k, hk, e⟩ := cd_ex (bl x i) (bl x' i)
  have h1 := cd_le (bl x) (bl x') i
  have ho := (off x i).isLt
  have ho' := (off x' i).isLt
  have hx : ∀ z : Si (5 * n), z i = ((5 * (bl z i).val + (off z i : ℕ) : ℕ) : ZMod (5 * n)) := fun z => by
    conv_lhs => rw [← AvP.pt_bl_off z]
    rfl
  have hk5 : ((5 * k : ℤ) : ZMod (5 * n)) = ((5 * (bl x i).val : ℕ) : ZMod (5 * n)) - ((5 * (bl x' i).val : ℕ) : ZMod (5 * n)) := by
    have h2 : ((k - ((bl x i).val : ℤ) + ((bl x' i).val : ℤ) : ℤ) : ZMod n) = 0 := by
      push_cast; rw [hk, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    obtain ⟨m, hm⟩ := h2
    have h3 : (5 * k : ℤ) = 5 * ((bl x i).val : ℤ) - 5 * ((bl x' i).val : ℤ) + ((5 * n : ℕ) : ℤ) * m := by push_cast; linear_combination 5 * hm
    rw [h3]; push_cast
    have h4 : (5 : ZMod (5 * n)) * (n : ZMod (5 * n)) = 0 := by
      have := ZMod.natCast_self (5 * n); push_cast at this; exact this
    rw [h4]; ring
  refine (cd_cast (5 * k + (off x i : ℤ) - (off x' i : ℤ)) ?_).trans ?_
  · rw [hx x, hx x']
    push_cast at hk5 ⊢
    rw [hk5]; ring
  · omega

end

/-! ## the site of height `i` over a fine site -/

variable {M N : ℕ} [NeZero M]

/-- block, offset, point in the types of the heights. -/
def bls (i : ℕ) (x : Si (side M (i + 1))) : Si (side M i) := bl (n := side M i) x
def ofs (i : ℕ) (x : Si (side M (i + 1))) : Offs := off (n := side M i) x
def pts (i : ℕ) (y : Si (side M i)) (t : Offs) : Si (side M (i + 1)) := pt (n := side M i) y t
theorem bls_pts (i : ℕ) (y : Si (side M i)) (t : Offs) : bls i (pts i y t) = y := AvP.bl_pt (n := side M i) y t
theorem ofs_pts (i : ℕ) (y : Si (side M i)) (t : Offs) : ofs i (pts i y t) = t := AvP.off_pt (n := side M i) y t
theorem pts_bls (i : ℕ) (x : Si (side M (i + 1))) : pts i (bls i x) (ofs i x) = x := AvP.pt_bl_off (n := side M i) x
theorem bls_add (i : ℕ) (x : Si (side M (i + 1))) (μ : Fin 3) : bls i (x + 5 • ev _ μ) = bls i x + ev _ μ := by
  have h2 : pts i (bls i x + ev _ μ) (ofs i x) = pts i (bls i x) (ofs i x) + 5 • ev _ μ := AvP.pt_shift (n := side M i) (bls i x) (ofs i x) μ
  rw [pts_bls] at h2
  rw [← h2, bls_pts]
theorem dT_bls (i : ℕ) (x x' : Si (side M (i + 1))) : dT x x' + 1 ≤ 5 * (dT (bls i x) (bls i x') + 1) := dT_bl (n := side M i) x x'

theorem prj_lt {i : ℕ} (h : i < N) (x : Si (side M N)) : prj N i x = bls i (prj N (i + 1) x) := desc_lt _ N _ h
theorem prj_self (x : Si (side M N)) : prj N N x = x := by
  unfold prj; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Si (side M i)) N x

theorem Qb_lt {i : ℕ} (h : i < N) (α : Bf M N) : Qb N i α = qbar (n := side M i) (Qb N (i + 1) α) := desc_lt _ N _ h
theorem Qb_lt' {i : ℕ} (h : i < N) (α : Bf M N) (y : Si (side M i)) (μ : Fin 3) :
    Qb N i α (y, μ) = (1 / 625 : ℂ) * ∑ t : Offs, ∑ s ∈ range 5, Qb N (i + 1) α (pts i y t + s • ev _ μ, μ) := congrFun (Qb_lt h α) (y, μ)
theorem Qb_self (α : Bf M N) : Qb N N α = α := by
  unfold Qb; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Bf M i) N α

theorem dT_prj {i : ℕ} (hi : i ≤ N) (x x' : Si (side M N)) : dT x x' + 1 ≤ 5 ^ (N - i) * (dT (prj N i x) (prj N i x') + 1) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [prj_self, prj_self]; simp
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have h2 := dT_bls i (prj N (i + 1) x) (prj N (i + 1) x')
    have hiN : i < N := by omega
    rw [← prj_lt hiN, ← prj_lt hiN] at h2
    calc _ ≤ _ := h1
      _ ≤ 5 ^ k * (5 * (dT (prj N i x) (prj N i x') + 1)) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring

theorem prj_add {i : ℕ} (hi : i ≤ N) (x : Si (side M N)) (μ : Fin 3) : prj N i (x + 5 ^ (N - i) • ev _ μ) = prj N i x + ev _ μ := by
  induction hk : N - i generalizing i x with
  | zero =>
    have : i = N := by omega
    subst this
    rw [prj_self, prj_self]; simp
  | succ k ih =>
    have h1 : ∀ (j : ℕ) (x : Si (side M N)), prj N (i + 1) (x + (j * 5 ^ k) • ev _ μ) = prj N (i + 1) x + j • ev _ μ := by
      intro j
      induction j with
      | zero => intro x; simp
      | succ j ihj =>
        intro x
        rw [Nat.succ_mul, add_smul, ← add_assoc, ih (by omega) _ (by omega), ihj, add_smul, one_smul, add_assoc]
    have hiN : i < N := by omega
    rw [prj_lt hiN, prj_lt hiN, pow_succ, mul_comm, h1 5 x, bls_add]

theorem prj_adds {i : ℕ} (hi : i ≤ N) (j : ℕ) (x : Si (side M N)) (μ : Fin 3) : prj N i (x + (j * 5 ^ (N - i)) • ev _ μ) = prj N i x + j • ev _ μ := by
  induction j with
  | zero => simp
  | succ j ihj => rw [Nat.succ_mul, add_smul, ← add_assoc, prj_add hi, ihj, add_smul, one_smul, add_assoc]

/-! ## the block of fine sites under a site -/

def fib (N i : ℕ) (y : Si (side M i)) : Finset (Si (side M N)) := univ.filter fun x => prj N i x = y
theorem mem_fib {i : ℕ} {y : Si (side M i)} {x : Si (side M N)} : x ∈ fib N i y ↔ prj N i x = y := by simp [fib]

theorem fib_self (y : Si (side M N)) : fib N N y = {y} := by ext x; simp [mem_fib, prj_self]

theorem sum_fib {E : Type*} [AddCommMonoid E] {i : ℕ} (hi : i < N) (y : Si (side M i)) (f : Si (side M N) → E) :
    ∑ x ∈ fib N i y, f x = ∑ t : Offs, ∑ x ∈ fib N (i + 1) (pts i y t), f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := fib N i y) (t := univ) (g := fun x => ofs i (prj N (i + 1) x)) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  rw [Finset.mem_filter, mem_fib, mem_fib, prj_lt hi]
  constructor
  · rintro ⟨h1, h2⟩; rw [← h1, ← h2, pts_bls]
  · intro h; rw [h]; exact ⟨bls_pts _ _ _, ofs_pts _ _ _⟩

theorem card_fib {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) : (fib N i y).card = 125 ^ (N - i) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [fib_self]; simp
  | succ k ih =>
    have h := sum_fib (E := ℕ) (by omega : i < N) y fun _ => 1
    rw [← Finset.card_eq_sum_ones] at h
    rw [h]
    simp only [← Finset.card_eq_sum_ones]
    rw [Finset.sum_congr rfl fun t _ => ih (i := i + 1) (by omega) (pts i y t) (by omega)]
    simp [pow_succ, mul_comm]

theorem fib_ne {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) : ∃ x : Si (side M N), prj N i x = y := by
  have h : (fib N i y).Nonempty := Finset.card_pos.1 (by rw [card_fib hi]; positivity)
  obtain ⟨x, hx⟩ := h
  exact ⟨x, mem_fib.1 hx⟩

/-- a fine site under a site. -/
def lft {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) : Si (side M N) := Classical.choose (fib_ne hi y)
theorem prj_lft {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) : prj N i (lft hi y) = y := Classical.choose_spec (fib_ne hi y)

theorem fib_add {E : Type*} [AddCommMonoid E] {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) (j : ℕ) (μ : Fin 3) (f : Si (side M N) → E) :
    ∑ x ∈ fib N i (y + j • ev _ μ), f x = ∑ x ∈ fib N i y, f (x + (j * 5 ^ (N - i)) • ev _ μ) := by
  symm
  refine Finset.sum_equiv (Equiv.addRight ((j * 5 ^ (N - i)) • ev _ μ)) (fun x => ?_) fun x _ => rfl
  rw [mem_fib, mem_fib]
  have := prj_adds hi j x μ
  show _ ↔ prj N i (x + (j * 5 ^ (N - i)) • ev _ μ) = _
  rw [this, add_left_inj]

theorem sum_fibers {E : Type*} [AddCommMonoid E] (i : ℕ) (f : Si (side M N) → E) : ∑ x, f x = ∑ y : Si (side M i), ∑ x ∈ fib N i y, f x :=
  (Finset.sum_fiberwise (s := univ) (g := prj N i) (f := f)).symm

/-! ## the linear average in closed form -/

theorem sum_range_mul' {E : Type*} [AddCommMonoid E] (a b : ℕ) (f : ℕ → E) : ∑ s ∈ range a, ∑ s' ∈ range b, f (s * b + s') = ∑ s ∈ range (a * b), f s := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

theorem Qb_eq {i : ℕ} (hi : i ≤ N) (α : Bf M N) (y : Si (side M i)) (μ : Fin 3) :
    Qb N i α (y, μ) = (1 / 625 : ℂ) ^ (N - i) * ∑ x ∈ fib N i y, ∑ j ∈ range (5 ^ (N - i)), α (x + j • ev _ μ, μ) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [fib_self, Qb_self]; simp
  | succ k ih =>
    have hk' : N - (i + 1) = k := by omega
    rw [Qb_lt' (by omega)]
    have h1 : ∀ (t : Offs) (s : ℕ), Qb N (i + 1) α (pts i y t + s • ev _ μ, μ) =
        (1 / 625 : ℂ) ^ k * ∑ x ∈ fib N (i + 1) (pts i y t), ∑ j ∈ range (5 ^ k), α (x + (s * 5 ^ k + j) • ev _ μ, μ) := by
      intro t s
      rw [ih (i := i + 1) (by omega) _ hk']
      congr 1
      have := fib_add (N := N) (i := i + 1) (by omega) (pts i y t) s μ (fun x => ∑ j ∈ range (5 ^ k), α (x + j • ev _ μ, μ))
      rw [hk'] at this
      refine this.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [add_smul, add_assoc]
    simp only [h1]
    rw [sum_fib (by omega), pow_succ, mul_comm ((1 / 625 : ℂ) ^ k), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ, mul_comm (5 ^ k) 5]
    exact sum_range_mul' 5 (5 ^ k) fun j => α (x + j • ev _ μ, μ)

end

end MiP
end PaperLean

end

/-! # Part C: norms of averages and phases -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g : ℝ}

theorem exp1_le : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.le).trans (by norm_num)
theorem expn_le (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le exp1_le k

theorem rate_le (_hg : 0 ≤ g) (hg1 : g ≤ 1) {d k : ℕ} (hd : d ≤ k * 5 ^ (N - h)) : Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (d : ℝ)) ≤ 3 ^ k := by
  refine le_trans (Real.exp_le_exp.2 ?_) (expn_le k)
  have h1 : (d : ℝ) ≤ k * 5 ^ (N - h) := by exact_mod_cast hd
  have h2 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - h) := by positivity
  have h3 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  calc g * (1 / 5 : ℝ) ^ (N - h) * (d : ℝ) ≤ 1 * (1 / 5 : ℝ) ^ (N - h) * (k * 5 ^ (N - h)) := by gcongr
    _ = k * ((1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h)) := by ring
    _ = k := by rw [h3, mul_one]

/-- moving a norm over a distance of at most `k` unit cubes. -/
theorem mv (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (k : ℕ) {x x' : Si (side M N)} (hd : dT x x' ≤ k * 5 ^ (N - h)) {F : s.Om → ℂ} {B : ℝ} (hF : s.NB x' F B) :
    s.NB x F (3 ^ k * B) := by
  refine (hF.move hs x x' zero_le_one).mono ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (rate_le hg hg1 hd) hF.nonneg

/-- a linear combination of functions that sit at different points. -/
theorem lin (hs : SysH N h g s) {ι : Type*} (J : Finset ι) (k : ι → ℂ) {f : ι → s.Om → ℂ} (p : ι → Si (side M N)) (x : Si (side M N)) {B : ℝ}
    (hf : ∀ i ∈ J, s.NB (p i) (f i) B) :
    s.NB x (fun ω => ∑ i ∈ J, k i * f i ω) ((∑ i ∈ J, ‖k i‖ * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x (p i) : ℝ))) * B) := by
  rw [Finset.sum_mul]
  refine Sys.NB.sum J fun i hi => ?_
  refine (((hf i hi).move hs x (p i) zero_le_one).const_mul (k i)).mono (le_of_eq ?_)
  ring

theorem mean_NB {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) {x : Si (side M N)} {f : Si (side M N) → s.Om → ℂ} {B : ℝ} (hf : ∀ x' ∈ fib N i y, s.NB x (f x') B) :
    s.NB x (fun ω => (1 / 125 : ℂ) ^ (N - i) * ∑ x' ∈ fib N i y, f x' ω) B := by
  refine ((Sys.NB.sum _ hf).const_mul _).mono (le_of_eq ?_)
  rw [Finset.sum_const, card_fib hi, nsmul_eq_mul, norm_pow]
  have : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
  rw [this]; push_cast
  rw [← mul_assoc, ← mul_pow]; norm_num

theorem pow_le_L {i : ℕ} (hhi : h ≤ i) : (5 : ℕ) ^ (N - i) ≤ 5 ^ (N - h) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem dT_fib {i : ℕ} (hi : i ≤ N) {x x' : Si (side M N)} (h : prj N i x' = prj N i x) : dT x x' ≤ 5 ^ (N - i) := by
  have := dT_prj hi x x'
  rw [h, dT_self] at this; omega

/-! ## averages of bond fields -/

theorem Qb_NB (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {α : s.Om → Bf M N} {B : ℝ} (hα : ∀ b, s.NB b.1 (fun ω => α ω b) B) (k : ℕ)
    {x : Si (side M N)} {y : Si (side M i)} (μ : Fin 3) (hx : ∀ x', prj N i x' = y → dT x x' ≤ k * 5 ^ (N - h)) : s.NB x (fun ω => Qb N i (α ω) (y, μ)) (3 ^ (k + 1) * B) := by
  simp only [Qb_eq hi]
  have h1 : ∀ x' ∈ fib N i y, s.NB x (fun ω => ∑ j ∈ range (5 ^ (N - i)), α ω (x' + j • ev _ μ, μ)) (5 ^ (N - i) * (3 ^ (k + 1) * B)) := by
    intro x' hx'
    refine (Sys.NB.sum (range (5 ^ (N - i))) (B := fun _ => 3 ^ (k + 1) * B) fun j hj => ?_).mono (by simp)
    refine mv hs hg hg1 (k + 1) ?_ (hα (x' + j • ev _ μ, μ))
    show dT x (x' + j • ev _ μ) ≤ _
    refine (dT_tri _ x' _).trans ?_
    have h2 := hx x' (mem_fib.1 hx')
    have h3 := dT_ev x' j μ
    have h4 := Finset.mem_range.1 hj
    have h5 : (5 : ℕ) ^ (N - i) ≤ 5 ^ (N - h) := pow_le_L hhi
    rw [add_mul, one_mul]; omega
  refine ((mean_NB hi y h1).const_mul ((1 / 5 : ℂ) ^ (N - i))).congr (fun ω => ?_) |>.mono (le_of_eq ?_)
  · rw [← mul_assoc, ← mul_pow]; norm_num
  · rw [norm_pow]
    have : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by norm_num
    rw [this, ← mul_assoc, ← mul_pow]; norm_num

theorem Qb_NB' (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {α : s.Om → Bf M N} {B : ℝ} (hα : ∀ b, s.NB b.1 (fun ω => α ω b) B)
    (x : Si (side M N)) (μ : Fin 3) : s.NB x (fun ω => Qb N i (α ω) (prj N i x, μ)) (9 * B) := by
  have := Qb_NB hs hg hg1 hhi hi hα 1 (x := x) (y := prj N i x) μ fun x' hx' => by
    rw [one_mul]; exact (dT_fib hi hx').trans (pow_le_L hhi)
  exact this.mono (le_of_eq (by norm_num))

/-! ## the path sums -/

/-- the path sum in the types of the heights. -/
def trS (i : ℕ) (c : Bf M (i + 1)) (y : Si (side M i)) (t : Offs) : ℂ := treeS (n := side M i) c y t
def twS (i : ℕ) (c : Bf M (i + 1)) (x : Si (side M (i + 1))) : ℂ := tw (n := side M i) c x
theorem twS_eq (i : ℕ) (c : Bf M (i + 1)) (x : Si (side M (i + 1))) : twS i c x = trS i c (bls i x) (ofs i x) - (1 / 125 : ℂ) * ∑ t : Offs, trS i c (bls i x) t := rfl
theorem th_eq (α : Bf M N) (x : Si (side M N)) : th N h α x = ∑ i ∈ Ico h N, (5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) α) (prj N (i + 1) x) := rfl

theorem trS_eq (i : ℕ) (c : Bf M (i + 1)) (y : Si (side M i)) (t : Offs) : trS i c y t =
    ∑ j ∈ range (t 2 : ℕ), c (pts i y ![0, 0, Fin.ofNat 5 j], 2) + ∑ j ∈ range (t 1 : ℕ), c (pts i y ![0, Fin.ofNat 5 j, t 2], 1) + ∑ j ∈ range (t 0 : ℕ), c (pts i y ![Fin.ofNat 5 j, t 1, t 2], 0) := by
  have hv : ∀ (μ : Fin 3) (j : ℕ), j ∈ range (t μ : ℕ) → ((Fin.ofNat 5 j : Fin 5) : ℕ) = j := fun μ j hj => by
    have h1 := Finset.mem_range.1 hj
    have h2 := (t μ).isLt
    exact Nat.mod_eq_of_lt (by omega)
  have e1 : ∀ j ∈ range (t 2 : ℕ), c (pts i y ![0, 0, Fin.ofNat 5 j], 2) = c (corner (n := side M i) y + j • ev (5 * side M i) 2, 2) := fun j hj => by
    have := AvP.corner_leg2 (n := side M i) y ![0, 0, Fin.ofNat 5 j]
    simp only [Matrix.cons_val] at this
    rw [hv 2 j hj] at this
    exact congrArg (fun p : Si (5 * side M i) => c (p, 2)) this.symm
  have e2 : ∀ j ∈ range (t 1 : ℕ), c (pts i y ![0, Fin.ofNat 5 j, t 2], 1) = c (corner (n := side M i) y + (t 2 : ℕ) • ev (5 * side M i) 2 + j • ev (5 * side M i) 1, 1) := fun j hj => by
    have := AvP.corner_leg21 (n := side M i) y ![0, Fin.ofNat 5 j, t 2]
    simp only [Matrix.cons_val] at this
    rw [hv 1 j hj] at this
    exact congrArg (fun p : Si (5 * side M i) => c (p, 1)) this.symm
  have e3 : ∀ j ∈ range (t 0 : ℕ), c (pts i y ![Fin.ofNat 5 j, t 1, t 2], 0) =
      c (corner (n := side M i) y + (t 2 : ℕ) • ev (5 * side M i) 2 + (t 1 : ℕ) • ev (5 * side M i) 1 + j • ev (5 * side M i) 0, 0) := fun j hj => by
    have := AvP.corner_legs (n := side M i) y ![Fin.ofNat 5 j, t 1, t 2]
    simp only [Matrix.cons_val] at this
    rw [hv 0 j hj] at this
    exact congrArg (fun p : Si (5 * side M i) => c (p, 0)) this.symm
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3]
  rfl

theorem trS_NB {i : ℕ} {x : Si (side M N)} {c : s.Om → Bf M (i + 1)} {y : Si (side M i)} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ b, bls i b.1 = y → s.NB x (fun ω => c ω b) B) (t : Offs) :
    s.NB x (fun ω => trS i (c ω) y t) (12 * B) := by
  simp only [trS_eq]
  have h1 : ∀ (μ : Fin 3) (f : ℕ → Bo (side M (i + 1))), (∀ j, bls i (f j).1 = y) → s.NB x (fun ω => ∑ j ∈ range (t μ : ℕ), c ω (f j)) (4 * B) := fun μ f hf => by
    refine (Sys.NB.sum (range (t μ : ℕ)) (B := fun _ => B) fun j _ => hc _ (hf j)).mono ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((t μ : ℕ) : ℝ) ≤ 4 := by have := (t μ).isLt; exact_mod_cast (by omega : (t μ : ℕ) ≤ 4)
    exact mul_le_mul_of_nonneg_right h2 hB
  refine (((h1 2 (fun j => (pts i y ![0, 0, Fin.ofNat 5 j], 2)) fun j => bls_pts _ _ _).add
    (h1 1 (fun j => (pts i y ![0, Fin.ofNat 5 j, t 2], 1)) fun j => bls_pts _ _ _)).add
    (h1 0 (fun j => (pts i y ![Fin.ofNat 5 j, t 1, t 2], 0)) fun j => bls_pts _ _ _)).mono (le_of_eq (by ring))

theorem twS_NB {i : ℕ} {x : Si (side M N)} {c : s.Om → Bf M (i + 1)} {z : Si (side M (i + 1))} {B : ℝ} (hB : 0 ≤ B) (hc : ∀ b, bls i b.1 = bls i z → s.NB x (fun ω => c ω b) B) :
    s.NB x (fun ω => twS i (c ω) z) (24 * B) := by
  simp only [twS_eq]
  refine ((trS_NB hB hc _).sub ((Sys.NB.sum univ (B := fun _ => 12 * B) fun t _ => trS_NB hB hc t).const_mul (1 / 125))).mono (le_of_eq ?_)
  have : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
  rw [this]; simp; ring

theorem geo (a : ℝ) (ha : 2 ≤ a) (N h : ℕ) : ∑ i ∈ Ico h N, a ^ (N - (i + 1)) ≤ a ^ (N - h) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∑ k ∈ range (N - h), a ^ (N - (h + k + 1)) = ∑ k ∈ range (N - h), a ^ k := by
    rw [← Finset.sum_range_reflect (fun k => a ^ k)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 1; omega
  rw [e]
  generalize N - h = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ a ^ m := by positivity
    nlinarith

theorem th_NB (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) {α : s.Om → Bf M N} {B : ℝ} (hB : 0 ≤ B) (hα : ∀ b, s.NB b.1 (fun ω => α ω b) B) (x : Si (side M N)) :
    s.NB x (fun ω => th N h (α ω) x) (216 * 5 ^ (N - h) * B) := by
  simp only [th_eq]
  have h1 : ∀ i ∈ Ico h N, s.NB x (fun ω => (5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) (α ω)) (prj N (i + 1) x)) (5 ^ (N - (i + 1)) * (216 * B)) := by
    intro i hi
    obtain ⟨hhi, hiN⟩ := Finset.mem_Ico.1 hi
    refine ((twS_NB (B := 9 * B) (by positivity) fun b hb => ?_).const_mul _).mono (le_of_eq ?_)
    · have := Qb_NB hs hg hg1 (i := i + 1) (by omega) (by omega) hα 1 (x := x) (y := b.1) b.2 fun x' hx' => by
        rw [one_mul]
        refine (dT_fib (i := i) (by omega) ?_).trans (pow_le_L hhi)
        rw [prj_lt hiN, prj_lt hiN, hx', hb]
      exact this.mono (le_of_eq (by norm_num))
    · rw [norm_pow]
      have : ‖(5 : ℂ)‖ = 5 := by norm_num
      rw [this]; ring
  refine (Sys.NB.sum _ h1).mono ?_
  rw [← Finset.sum_mul]
  have := geo 5 (by norm_num) N h
  calc _ ≤ 5 ^ (N - h) * (216 * B) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-! ## the columns of the phases -/

theorem trS_norm {i : ℕ} (c : Bf M (i + 1)) (y : Si (side M i)) (t : Offs) : ‖trS i c y t‖ ≤ 12 * ∑ b ∈ univ.filter (fun b : Bo (side M (i + 1)) => bls i b.1 = y), ‖c b‖ := by
  rw [trS_eq]
  set S := ∑ b ∈ univ.filter (fun b : Bo (side M (i + 1)) => bls i b.1 = y), ‖c b‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∀ (μ : Fin 3) (f : ℕ → Bo (side M (i + 1))), (∀ j, bls i (f j).1 = y) → ‖∑ j ∈ range (t μ : ℕ), c (f j)‖ ≤ 4 * S := fun μ f hf => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => S) fun j _ => Finset.single_le_sum (f := fun b => ‖c b‖) (fun _ _ => norm_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf j⟩)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ((t μ : ℕ) : ℝ) ≤ 4 := by have := (t μ).isLt; exact_mod_cast (by omega : (t μ : ℕ) ≤ 4)
    exact mul_le_mul_of_nonneg_right h2 hS0
  refine (norm_add₃_le).trans ?_
  have a1 := h1 2 (fun j => (pts i y ![0, 0, Fin.ofNat 5 j], 2)) fun j => bls_pts _ _ _
  have a2 := h1 1 (fun j => (pts i y ![0, Fin.ofNat 5 j, t 2], 1)) fun j => bls_pts _ _ _
  have a3 := h1 0 (fun j => (pts i y ![Fin.ofNat 5 j, t 1, t 2], 0)) fun j => bls_pts _ _ _
  linarith

theorem twS_norm {i : ℕ} (c : Bf M (i + 1)) (z : Si (side M (i + 1))) : ‖twS i c z‖ ≤ 24 * ∑ b ∈ univ.filter (fun b : Bo (side M (i + 1)) => bls i b.1 = bls i z), ‖c b‖ := by
  rw [twS_eq]
  refine (norm_sub_le _ _).trans ?_
  have h1 := trS_norm c (bls i z)
  have h2 : ‖(1 / 125 : ℂ) * ∑ t : Offs, trS i c (bls i z) t‖ ≤ 12 * ∑ b ∈ univ.filter (fun b : Bo (side M (i + 1)) => bls i b.1 = bls i z), ‖c b‖ := by
    rw [norm_mul]
    have : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    rw [this]
    have h3 := (norm_sum_le univ fun t : Offs => trS i c (bls i z) t).trans (Finset.sum_le_sum fun t _ => h1 t)
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((univ : Finset Offs).card : ℝ) = 125 := by simp
    rw [h4] at h3
    linarith
  linarith [h1 (ofs i z)]

/-- the columns of the averages. -/
theorem Qb_col {j : ℕ} (hj : j ≤ N) (e : Bo (side M N)) : ∑ b, ‖Qb N j (Pi.single e 1) b‖ ≤ (1 / 125 : ℝ) ^ (N - j) := by
  have h1 : ∀ b : Bo (side M j), ‖Qb N j (Pi.single e 1) b‖ ≤ (1 / 625 : ℝ) ^ (N - j) * ∑ x ∈ fib N j b.1, ∑ k ∈ range (5 ^ (N - j)), ‖(Pi.single e 1 : Bf M N) (x + k • ev _ b.2, b.2)‖ := by
    rintro ⟨y, μ⟩
    rw [Qb_eq hj, norm_mul, norm_pow]
    have : ‖(1 / 625 : ℂ)‖ = 1 / 625 := by norm_num
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
  have h2 : ∀ μ : Fin 3, ∑ y : Si (side M j), ∑ x ∈ fib N j y, ∑ k ∈ range (5 ^ (N - j)), ‖(Pi.single e 1 : Bf M N) (x + k • ev _ μ, μ)‖ = if μ = e.2 then (5 : ℝ) ^ (N - j) else 0 := by
    intro μ
    rw [← sum_fibers (N := N) j fun x => ∑ k ∈ range (5 ^ (N - j)), ‖(Pi.single e 1 : Bf M N) (x + k • ev _ μ, μ)‖, Finset.sum_comm]
    have h3 : ∀ k : ℕ, ∑ x : Si (side M N), ‖(Pi.single e 1 : Bf M N) (x + k • ev _ μ, μ)‖ = if μ = e.2 then 1 else 0 := by
      intro k
      rw [← (Equiv.subRight (k • ev (side M N) μ)).sum_comp]
      simp only [Equiv.subRight_apply, sub_add_cancel]
      split_ifs with hμ
      · subst hμ
        rw [Finset.sum_eq_single e.1]
        · simp
        · intro x _ hx
          rw [Pi.single_apply, ite_eq_right (fun h => hx (congrArg Prod.fst h)), norm_zero]
        · simp
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [Pi.single_apply, ite_eq_right (fun h => hμ (congrArg Prod.snd h)), norm_zero]
    rw [Finset.sum_congr rfl fun k _ => h3 k]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun μ _ => h2 μ, Finset.sum_ite_eq' univ e.2, ite_eq_left (Finset.mem_univ _), ← mul_pow]
  norm_num

theorem Qb_supp {j : ℕ} (hj : j ≤ N) (e : Bo (side M N)) (b : Bo (side M j)) (h0 : Qb N j (Pi.single e 1) b ≠ 0) : ∃ x, prj N j x = b.1 ∧ dT x e.1 ≤ 5 ^ (N - j) := by
  obtain ⟨y, μ⟩ := b
  rw [Qb_eq hj] at h0
  obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h0)
  obtain ⟨k, hk, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨x, mem_fib.1 hx, ?_⟩
  have h3 : (x + k • ev _ μ, μ) = e := by
    by_contra hne
    exact h2 (by rw [Pi.single_apply, ite_eq_right hne])
  rw [← h3]
  exact (dT_ev x k μ).trans (Finset.mem_range.1 hk).le

theorem th_col (hg : 0 ≤ g) (hg1 : g ≤ 1) (e : Bo (side M N)) :
    ∑ x, ‖th N h (Pi.single e 1) x‖ * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT e.1 x : ℝ)) ≤ 27000 * 5 ^ (N - h) := by
  set w := fun x => Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT e.1 x : ℝ)) with hw
  have h1 : ∀ i ∈ Ico h N, ∑ x, ‖(5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) (Pi.single e 1)) (prj N (i + 1) x)‖ * w x ≤ 5 ^ (N - (i + 1)) * 27000 := by
    intro i hi
    obtain ⟨hhi, hiN⟩ := Finset.mem_Ico.1 hi
    set q : Bf M (i + 1) := Qb N (i + 1) (Pi.single e 1) with hq
    have h2 : ∀ x, ‖(5 : ℂ) ^ (N - (i + 1)) * twS i q (prj N (i + 1) x)‖ * w x ≤ 5 ^ (N - (i + 1)) * (216 * ∑ b, if bls i b.1 = prj N i x then ‖q b‖ else 0) := by
      intro x
      have hw0 : 0 ≤ w x := (Real.exp_pos _).le
      rw [norm_mul, norm_pow, mul_assoc]
      have : ‖(5 : ℂ)‖ = 5 := by norm_num
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right (twS_norm q _) hw0).trans ?_
      rw [← prj_lt hiN, Finset.sum_filter, mul_assoc, Finset.sum_mul, show (216 : ℝ) = 24 * 9 by norm_num, mul_assoc (24 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs with hb
      · by_cases hb0 : q b = 0
        · simp [hb0]
        · obtain ⟨x', hx', hd⟩ := Qb_supp (by omega) e b hb0
          have h3 : w x ≤ 3 ^ 2 := by
            refine rate_le hg hg1 ?_
            have h4 := dT_tri e.1 x' x
            rw [dT_comm e.1 x'] at h4
            have h5 := dT_fib (i := i) (by omega) (x := x') (x' := x) (by rw [prj_lt hiN x', hx', hb])
            have h6 : (5 : ℕ) ^ (N - i) ≤ 5 ^ (N - h) := pow_le_L hhi
            have h7 : (5 : ℕ) ^ (N - (i + 1)) ≤ 5 ^ (N - h) := pow_le_L (by omega)
            omega
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (h3.trans (by norm_num)) (norm_nonneg _)
      · simp
    refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : ∀ b : Bo (side M (i + 1)), ∑ x : Si (side M N), (if bls i b.1 = prj N i x then ‖q b‖ else 0) = 125 ^ (N - i) * ‖q b‖ := by
      intro b
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : univ.filter (fun x : Si (side M N) => bls i b.1 = prj N i x) = fib N i (bls i b.1) := by
        ext x; simp [fib, eq_comm]
      rw [this, card_fib (by omega)]; push_cast; rfl
    rw [Finset.sum_congr rfl fun b _ => h3 b, ← Finset.mul_sum]
    have h4 := Qb_col (N := N) (j := i + 1) (by omega) e
    have h5 : (125 : ℝ) ^ (N - i) * (1 / 125 : ℝ) ^ (N - (i + 1)) = 125 := by
      have : N - i = (N - (i + 1)) + 1 := by omega
      rw [this, pow_succ, mul_right_comm, ← mul_pow]; norm_num
    calc 216 * ((125 : ℝ) ^ (N - i) * ∑ b, ‖q b‖) ≤ 216 * ((125 : ℝ) ^ (N - i) * (1 / 125 : ℝ) ^ (N - (i + 1))) := by gcongr
      _ = 27000 := by rw [h5]; norm_num
  calc _ ≤ ∑ x, ∑ i ∈ Ico h N, ‖(5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) (Pi.single e 1)) (prj N (i + 1) x)‖ * w x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_mul, th_eq]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ i ∈ Ico h N, ∑ x, ‖(5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) (Pi.single e 1)) (prj N (i + 1) x)‖ * w x := Finset.sum_comm
    _ ≤ ∑ i ∈ Ico h N, 5 ^ (N - (i + 1)) * 27000 := Finset.sum_le_sum h1
    _ = (∑ i ∈ Ico h N, 5 ^ (N - (i + 1))) * 27000 := by rw [Finset.sum_mul]
    _ ≤ 5 ^ (N - h) * 27000 := mul_le_mul_of_nonneg_right (geo 5 (by norm_num) N h) (by norm_num)
    _ = _ := by ring

end

end MiP
end PaperLean

end

/-! # Part D: the scalar propagator from the printed input -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M]

/-- the coefficient of the averaging term in the units of the finest lattice. -/
def pc (N h : ℕ) : ℝ := pin (N - h) * (1 / 25 : ℝ) ^ (N - h)

/-- the free operator, on real and on complex fields. -/
def AR (M N h : ℕ) [NeZero M] : (Si (side M N) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ) where
  toFun φ x := ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + pc N h * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), φ x')
  map_add' φ φ' := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib, Fin.sum_univ_three]; ring
  map_smul' c φ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_three, RingHom.id_apply]; ring

def A0 (M N h : ℕ) [NeZero M] : (Si (side M N) → ℂ) →ₗ[ℂ] (Si (side M N) → ℂ) where
  toFun φ x := ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + (pc N h : ℂ) * ((1 / 125 : ℂ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), φ x')
  map_add' φ φ' := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib, Fin.sum_univ_three]; ring
  map_smul' c φ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_three, RingHom.id_apply]; ring

theorem A0_apply (φ : Si (side M N) → ℂ) (x : Si (side M N)) : A0 M N h φ x =
    ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + (pc N h : ℂ) * ((1 / 125 : ℂ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), φ x') := rfl
theorem AR_apply (φ : Si (side M N) → ℝ) (x : Si (side M N)) : AR M N h φ x =
    ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + pc N h * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), φ x') := rfl

theorem A0_real (φ : Si (side M N) → ℝ) (x : Si (side M N)) : A0 M N h (fun x => (φ x : ℂ)) x = (AR M N h φ x : ℂ) := by
  rw [A0_apply, AR_apply]; push_cast; rfl

theorem AR_re (φ : Si (side M N) → ℂ) (x : Si (side M N)) : AR M N h (fun x => (φ x).re) x = (A0 M N h φ x).re := by
  have e : A0 M N h φ x = ((AR M N h (fun x => (φ x).re) x : ℝ) : ℂ) + Complex.I * ((AR M N h (fun x => (φ x).im) x : ℝ) : ℂ) := by
    rw [← A0_real, ← A0_real]
    have : φ = (fun x => ((φ x).re : ℂ)) + Complex.I • fun x => ((φ x).im : ℂ) := by
      funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [mul_comm]; exact (Complex.re_add_im _).symm
    conv_lhs => rw [this, map_add, map_smul]
    rfl
  rw [e]; simp

theorem AR_im (φ : Si (side M N) → ℂ) (x : Si (side M N)) : AR M N h (fun x => (φ x).im) x = (A0 M N h φ x).im := by
  have := AR_re (h := h) (fun x => -Complex.I * φ x) x
  have e : A0 M N h (fun x => -Complex.I * φ x) x = -Complex.I * A0 M N h φ x := congrFun (map_smul (A0 M N h) (-Complex.I) φ) x
  rw [e] at this
  simpa using this

/-- the printed bound for the operator without mass. -/
structure LitB (M N h M₁ : ℕ) [NeZero M] (δ₀ c₀ : ℝ) : Prop where
  bd : ∀ (μ : ℝ), 0 < μ → ∀ φ f : Si (side M N) → ℝ, (∀ x, (25 : ℝ) ^ (N - h) * AR M N h φ x + μ * φ x = f x) →
    ∀ (x : Si (side M N)) (D : ℕ) (B : ℝ), (∀ x', |f x'| ≤ B) → (∀ x', f x' ≠ 0 → D ≤ dT (prj N h x) (prj N h x')) →
      |φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x + ev _ ν) - φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B

theorem le_of_mu {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ μ : ℝ, 0 < μ → a ≤ b + c * μ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (c + 1)) (by positivity)).trans ?_
  have : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

section
variable {M₁ : ℕ} {δ₀ c₀ : ℝ} (hc : 0 < c₀) (H : LitB M N h M₁ δ₀ c₀)
include hc H

theorem AR_inj {φ : Si (side M N) → ℝ} (h0 : ∀ x, AR M N h φ x = 0) : φ = 0 := by
  funext x
  have hS : ∀ x', |φ x'| ≤ ∑ z, |φ z| := fun x' => Finset.single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x')
  have : |φ x| ≤ 0 := by
    refine le_of_mu (c := c₀ * ∑ z, |φ z|) (by have := Finset.sum_nonneg fun z (_ : z ∈ univ) => abs_nonneg (φ z); positivity) fun μ hμ => ?_
    have := (H.bd μ hμ φ (fun x => μ * φ x) (fun x => by rw [h0 x]; ring) x 0 (μ * ∑ z, |φ z|) (fun x' => by
      rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left (hS x') hμ.le) (fun _ _ => Nat.zero_le _)).1
    refine this.trans (le_of_eq ?_)
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero]; ring
  simpa using this

theorem AR_bd {φ f : Si (side M N) → ℝ} (h0 : ∀ x, AR M N h φ x = f x) (x : Si (side M N)) (D : ℕ) (B : ℝ) (hB : ∀ x', |f x'| ≤ B)
    (hD : ∀ x', f x' ≠ 0 → D ≤ dT (prj N h x) (prj N h x')) :
    |φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B * 25 ^ (N - h) ∧ ∀ ν, |φ (x + ev _ ν) - φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B * 5 ^ (N - h) := by
  have hS : ∀ x', |φ x'| ≤ ∑ z, |φ z| := fun x' => Finset.single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x')
  have hS0 := Finset.sum_nonneg fun z (_ : z ∈ univ) => abs_nonneg (φ z)
  have h5 : (0 : ℝ) < 5 ^ (N - h) := by positivity
  have h25 : (25 : ℝ) ^ (N - h) = 5 ^ (N - h) * 5 ^ (N - h) := by rw [← mul_pow]; norm_num
  have key : ∀ μ : ℝ, 0 < μ → |φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * (25 ^ (N - h) * B) + c₀ * (∑ z, |φ z|) * μ ∧
      ∀ ν, 5 ^ (N - h) * |φ (x + ev _ ν) - φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * (25 ^ (N - h) * B) + c₀ * (∑ z, |φ z|) * μ := by
    intro μ hμ
    let T : (Si (side M N) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ) := (25 : ℝ) ^ (N - h) • AR M N h + μ • LinearMap.id
    have hT : ∀ φ x, T φ x = (25 : ℝ) ^ (N - h) * AR M N h φ x + μ * φ x := fun _ _ => rfl
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      funext x
      have := (H.bd μ hμ m 0 (fun x => by rw [← hT, hm]) x 0 0 (fun _ => by simp) (fun _ _ => Nat.zero_le _)).1
      simpa using this
    obtain ⟨ψ, hψ⟩ := LinearMap.injective_iff_surjective.1 hinj ((25 : ℝ) ^ (N - h) • f)
    have hψ' : ∀ x, (25 : ℝ) ^ (N - h) * AR M N h ψ x + μ * ψ x = (25 : ℝ) ^ (N - h) * f x := fun x => by rw [← hT, hψ]; rfl
    have b1 := H.bd μ hμ ψ _ hψ' x D (25 ^ (N - h) * B) (fun x' => by
      rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (hB x') (by positivity)) (fun x' hx' => hD x' (right_ne_zero_of_mul hx'))
    have b2 := H.bd μ hμ (φ - ψ) (fun x => μ * φ x) (fun x => by
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, h0 x]; linear_combination -hψ' x) x 0 (μ * ∑ z, |φ z|) (fun x' => by
      rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left (hS x') hμ.le) (fun _ _ => Nat.zero_le _)
    have e0 : c₀ * Real.exp (-δ₀ * ((0 : ℕ) : ℝ)) * (μ * ∑ z, |φ z|) = c₀ * (∑ z, |φ z|) * μ := by simp; ring
    rw [e0] at b2
    refine ⟨?_, fun ν => ?_⟩
    · have : φ x = ψ x + (φ - ψ) x := by simp
      rw [this]; exact (abs_add_le _ _).trans (add_le_add b1.1 b2.1)
    · have : φ (x + ev _ ν) - φ x = (ψ (x + ev _ ν) - ψ x) + ((φ - ψ) (x + ev _ ν) - (φ - ψ) x) := by simp only [Pi.sub_apply]; ring
      rw [this]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) h5.le).trans ?_
      rw [mul_add]; exact add_le_add (b1.2 ν) (b2.2 ν)
  refine ⟨?_, fun ν => ?_⟩
  · refine (le_of_mu (by positivity) fun μ hμ => (key μ hμ).1).trans (le_of_eq (by ring))
  · have := le_of_mu (by positivity) fun μ hμ => (key μ hμ).2 ν
    rw [h25] at this
    refine le_of_mul_le_mul_left (this.trans (le_of_eq ?_)) h5
    ring

/-- the kernel of the inverse. -/
theorem kerG : ∃ G : Si (side M N) → Si (side M N) → ℝ, (∀ (f : Si (side M N) → ℝ) x, AR M N h (fun x => ∑ x', G x x' * f x') x = f x) ∧
    (∀ x (y : Si (side M h)), ∑ x' ∈ fib N h y, |G x x'| ≤ c₀ * Real.exp (-δ₀ * (dT (prj N h x) y : ℝ)) * 25 ^ (N - h)) ∧
    ∀ x ν (y : Si (side M h)), ∑ x' ∈ fib N h y, |G (x + ev _ ν) x' - G x x'| ≤ c₀ * Real.exp (-δ₀ * (dT (prj N h x) y : ℝ)) * 5 ^ (N - h) := by
  have hinj : Function.Injective (AR M N h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun m hm => AR_inj hc H fun x => by rw [hm]; rfl
  let e := LinearEquiv.ofInjectiveEndo (AR M N h) hinj
  have he : ∀ f, AR M N h (e.symm f) = f := fun f => e.apply_symm_apply f
  let G : Si (side M N) → Si (side M N) → ℝ := fun x x' => e.symm (Pi.single x' 1) x
  have hG : ∀ (f : Si (side M N) → ℝ) x, ∑ x', G x x' * f x' = e.symm f x := by
    intro f x
    have := congrFun (LinearMap.pi_apply_eq_sum_univ (e.symm.toLinearMap : (Si (side M N) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ)) f) x
    rw [Finset.sum_apply] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    have hs : (Pi.single x' 1 : Si (side M N) → ℝ) = fun j => if x' = j then 1 else 0 := by
      funext z; simp [Pi.single_apply, eq_comm]
    show e.symm (Pi.single x' 1) x = _
    rw [hs]; rfl
  refine ⟨G, fun f x => ?_, fun x y => ?_, fun x ν y => ?_⟩
  · have : (fun x => ∑ x', G x x' * f x') = e.symm f := funext (hG f)
    rw [this, he]
  · let f : Si (side M N) → ℝ := fun x' => if prj N h x' = y then (SignType.sign (G x x') : ℝ) else 0
    have h1 : e.symm f x = ∑ x' ∈ fib N h y, |G x x'| := by
      rw [← hG, fib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ => ?_
      simp only [f]; split_ifs
      · rw [mul_comm, sign_mul_self]
      · simp
    have h2 := (AR_bd hc H (φ := e.symm f) (f := f) (fun x => by rw [he]) x (dT (prj N h x) y) 1 (fun x' => by
      simp only [f]; split_ifs
      · rcases SignType.sign (G x x') with _ | _ | _ <;> simp
      · simp) (fun x' hx' => by
        have : prj N h x' = y := by by_contra hne; exact hx' (by simp only [f]; rw [ite_eq_right hne])
        rw [this])).1
    rw [h1] at h2
    refine (le_abs_self _).trans (h2.trans (le_of_eq (by ring)))
  · let f : Si (side M N) → ℝ := fun x' => if prj N h x' = y then (SignType.sign (G (x + ev _ ν) x' - G x x') : ℝ) else 0
    have h1 : e.symm f (x + ev _ ν) - e.symm f x = ∑ x' ∈ fib N h y, |G (x + ev _ ν) x' - G x x'| := by
      rw [← hG, ← hG, ← Finset.sum_sub_distrib, fib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← sub_mul]
      simp only [f]; split_ifs
      · rw [mul_comm, sign_mul_self]
      · simp
    have h2 := (AR_bd hc H (φ := e.symm f) (f := f) (fun x => by rw [he]) x (dT (prj N h x) y) 1 (fun x' => by
      simp only [f]; split_ifs
      · rcases SignType.sign (G (x + ev _ ν) x' - G x x') with _ | _ | _ <;> simp
      · simp) (fun x' hx' => by
        have : prj N h x' = y := by by_contra hne; exact hx' (by simp only [f]; rw [ite_eq_right hne])
        rw [this])).2 ν
    rw [h1] at h2
    refine (le_abs_self _).trans (h2.trans (le_of_eq (by ring)))

theorem A0_inj {φ : Si (side M N) → ℂ} (h0 : ∀ x, A0 M N h φ x = 0) : φ = 0 := by
  have h1 := AR_inj hc H (φ := fun x => (φ x).re) fun x => by rw [AR_re, h0 x]; rfl
  have h2 := AR_inj hc H (φ := fun x => (φ x).im) fun x => by rw [AR_im, h0 x]; rfl
  funext x
  exact Complex.ext (congrFun h1 x) (congrFun h2 x)

end

/-- weighted sums of a kernel that decays in unit cubes. -/
theorem wsum (hhN : h ≤ N) {g δ₀ K : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (hgδ : g ≤ δ₀ / 2) (hδ : 0 < δ₀) (hK : 0 ≤ K) (x : Si (side M N)) (k : Si (side M N) → ℝ)
    (hk : ∀ y : Si (side M h), ∑ x' ∈ fib N h y, |k x'| ≤ K * Real.exp (-δ₀ * (dT (prj N h x) y : ℝ))) :
    ∑ x', |k x'| * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ)) ≤ 3 * ToP.Ssh (δ₀ / 2) * K := by
  rw [sum_fibers (N := N) h]
  have h1 : ∀ y : Si (side M h), ∑ x' ∈ fib N h y, |k x'| * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ)) ≤ 3 * K * Real.exp (-(δ₀ / 2) * (dT (prj N h x) y : ℝ)) := by
    intro y
    have h2 : ∀ x' ∈ fib N h y, |k x'| * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ)) ≤ |k x'| * (3 * Real.exp (g * (dT (prj N h x) y : ℝ))) := by
      intro x' hx'
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h3 := dT_prj hhN x x'
      rw [mem_fib.1 hx'] at h3
      have h4 : (dT x x' : ℝ) ≤ 5 ^ (N - h) * ((dT (prj N h x) y : ℝ) + 1) := by
        have : dT x x' ≤ 5 ^ (N - h) * (dT (prj N h x) y + 1) := by omega
        exact_mod_cast this
      have h5 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
      have h6 : g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ) ≤ 1 + g * (dT (prj N h x) y : ℝ) := by
        calc _ ≤ g * (1 / 5 : ℝ) ^ (N - h) * (5 ^ (N - h) * ((dT (prj N h x) y : ℝ) + 1)) := by gcongr
          _ = g * ((1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h)) * ((dT (prj N h x) y : ℝ) + 1) := by ring
          _ ≤ _ := by rw [h5]; linarith
      refine (Real.exp_le_exp.2 h6).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right exp1_le (Real.exp_pos _).le
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hk y) (by positivity)).trans ?_
    have h7 : Real.exp (-δ₀ * (dT (prj N h x) y : ℝ)) * Real.exp (g * (dT (prj N h x) y : ℝ)) ≤ Real.exp (-(δ₀ / 2) * (dT (prj N h x) y : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ (dT (prj N h x) y : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc _ = 3 * K * (Real.exp (-δ₀ * (dT (prj N h x) y : ℝ)) * Real.exp (g * (dT (prj N h x) y : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (ToP.shell cubesT (by positivity : 0 < δ₀ / 2) (prj N h x)) (by positivity)).trans (le_of_eq (by ring))

/-- the scalar propagator of one torus and one height: kernel, inverse, weighted bounds. -/
structure SG (M N h : ℕ) [NeZero M] (g C : ℝ) where
  G : Si (side M N) → Si (side M N) → ℝ
  right : ∀ (f : Si (side M N) → ℂ) x, A0 M N h (fun x => ∑ x', (G x x' : ℂ) * f x') x = f x
  left : ∀ (φ : Si (side M N) → ℂ) x, ∑ x', (G x x' : ℂ) * A0 M N h φ x' = φ x
  bd : ∀ x, ∑ x', |G x x'| * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ)) ≤ C * 25 ^ (N - h)
  dbd : ∀ x ν, ∑ x', |G (x + ev _ ν) x' - G x x'| * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ)) ≤ C * 5 ^ (N - h)

theorem scalarG (hL : LitScalar) : ∃ (M₁ : ℕ) (δ₀ C : ℝ), 0 < M₁ ∧ 0 < δ₀ ∧ 1 ≤ C ∧ ∀ g : ℝ, 0 ≤ g → g ≤ 1 → g ≤ δ₀ / 2 → ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h < N → Nonempty (SG M N h g C) := by
  obtain ⟨M₁, δ₀, c₀, hM₁, hδ, hc, H⟩ := hL
  refine ⟨M₁, δ₀, 3 * ToP.Ssh (δ₀ / 2) * c₀ + 1, hM₁, hδ, by have := ToP.Ssh_nonneg (δ₀ / 2); nlinarith [mul_nonneg this hc.le], ?_⟩
  intro g hg hg1 hgδ M N h _ hM hhN
  have h25 : (25 : ℝ) ^ (N - h) * (1 / 25 : ℝ) ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have HB : LitB M N h M₁ δ₀ c₀ := ⟨fun μ hμ φ f hf x D B hB hD => by
    refine H M N h hM hhN μ hμ φ f (fun x => ?_) x D B hB hD
    rw [← hf x, AR_apply]
    unfold pc fib
    linear_combination (-(pin (N - h) * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N h x' = prj N h x), φ x'))) * h25⟩
  obtain ⟨G, h1, h2, h3⟩ := kerG hc HB
  have hr : ∀ (f : Si (side M N) → ℂ) x, A0 M N h (fun x => ∑ x', (G x x' : ℂ) * f x') x = f x := by
    intro f x
    have e1 : (fun x => ∑ x', (G x x' : ℂ) * f x') = ∑ x', f x' • fun x => (G x x' : ℂ) := by
      funext x; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, map_sum, Finset.sum_apply]
    have e2 : ∀ x', A0 M N h (f x' • fun x => (G x x' : ℂ)) x = if x = x' then f x' else 0 := by
      intro x'
      rw [map_smul, Pi.smul_apply, A0_real, smul_eq_mul]
      have := h1 (Pi.single x' 1) x
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      rw [this]; split_ifs <;> simp
    simp [e2]
  refine ⟨⟨G, hr, fun φ x => ?_, fun x => ?_, fun x ν => ?_⟩⟩
  · have := A0_inj hc HB (φ := (fun x => ∑ x', (G x x' : ℂ) * A0 M N h φ x') - φ) fun x => by
      rw [map_sub, Pi.sub_apply, hr, sub_self]
    have := congrFun this x
    exact sub_eq_zero.1 this
  · refine (wsum hhN.le hg hg1 hgδ hδ (K := c₀ * 25 ^ (N - h)) (by positivity) x (G x) fun y => (h2 x y).trans (le_of_eq (by ring))).trans ?_
    have : (0 : ℝ) < 25 ^ (N - h) := by positivity
    nlinarith
  · refine (wsum hhN.le hg hg1 hgδ hδ (K := c₀ * 5 ^ (N - h)) (by positivity) x (fun x' => G (x + ev _ ν) x' - G x x') fun y => (h3 x ν y).trans (le_of_eq (by ring))).trans ?_
    have : (0 : ℝ) < 5 ^ (N - h) := by positivity
    nlinarith

end

end MiP
end PaperLean

end

/-! # Part E: the kernels of the gauge field -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc : ℝ}

theorem exp_shift (hg : 0 ≤ g) (hg1 : g ≤ 1) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x x' : Si (side M N)) :
    Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ)) ≤ 3 * Real.exp (g * (dT (prj N i x) (prj N i x') : ℝ)) := by
  have h3 := dT_prj hi x x'
  have h4 : (dT x x' : ℝ) ≤ 5 ^ (N - h) * ((dT (prj N i x) (prj N i x') : ℝ) + 1) := by
    have h5 : dT x x' ≤ 5 ^ (N - i) * (dT (prj N i x) (prj N i x') + 1) := by omega
    have h6 := h5.trans (Nat.mul_le_mul_right _ (pow_le_L (N := N) hhi))
    exact_mod_cast h6
  have h5 : (1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have h6 : g * (1 / 5 : ℝ) ^ (N - h) * (dT x x' : ℝ) ≤ 1 + g * (dT (prj N i x) (prj N i x') : ℝ) := by
    calc _ ≤ g * (1 / 5 : ℝ) ^ (N - h) * (5 ^ (N - h) * ((dT (prj N i x) (prj N i x') : ℝ) + 1)) := by gcongr
      _ = g * ((1 / 5 : ℝ) ^ (N - h) * 5 ^ (N - h)) * ((dT (prj N i x) (prj N i x') : ℝ) + 1) := by ring
      _ ≤ _ := by rw [h5]; linarith
  refine (Real.exp_le_exp.2 h6).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right exp1_le (Real.exp_pos _).le

theorem exp_half (hgδ : g ≤ δ / 2) (d : ℕ) : Real.exp (-δ * (d : ℝ)) * Real.exp (g * (d : ℝ)) ≤ Real.exp (-(δ / 2) * (d : ℝ)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- sums over the bonds of the height `i` of a decaying kernel, with the weights. -/
theorem ksum (hg : 0 ≤ g) (hg1 : g ≤ 1) (hgδ : g ≤ δ / 2) (hδ : 0 < δ) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) {m : ℝ} (hm : 0 ≤ m) (k : Bo (side M i) → ℝ)
    (hk : ∀ e, |k e| ≤ m * Real.exp (-δ * (dT (prj N i x) e.1 : ℝ))) :
    ∑ e, ‖(k e : ℂ)‖ * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x (lft hi e.1) : ℝ)) ≤ 9 * ToP.Ssh (δ / 2) * m := by
  have h1 : ∀ e, ‖(k e : ℂ)‖ * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x (lft hi e.1) : ℝ)) ≤ 3 * m * Real.exp (-(δ / 2) * (dT (prj N i x) e.1 : ℝ)) := by
    intro e
    have h2 := exp_shift hg hg1 hhi hi x (lft hi e.1)
    rw [prj_lft] at h2
    have h3 : ‖(k e : ℂ)‖ = |k e| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h3]
    calc _ ≤ (m * Real.exp (-δ * (dT (prj N i x) e.1 : ℝ))) * (3 * Real.exp (g * (dT (prj N i x) e.1 : ℝ))) := mul_le_mul (hk e) h2 (Real.exp_pos _).le (by positivity)
      _ = 3 * m * (Real.exp (-δ * (dT (prj N i x) e.1 : ℝ)) * Real.exp (g * (dT (prj N i x) e.1 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_half hgδ _) (by positivity)
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have := ToP.shell (cubesT (n := side M i)) (by positivity : 0 < δ / 2) (prj N i x)
  calc _ ≤ 3 * m * (((3 : ℕ) : ℝ) * ToP.Ssh (δ / 2)) := by gcongr
    _ = _ := by push_cast; ring

/-- the constant of one gauge kernel. -/
def cK (δ Mc : ℝ) : ℝ := 9 * ToP.Ssh (δ / 2) * Mc

theorem cK_nonneg (hMc : 0 ≤ Mc) : 0 ≤ cK δ Mc := by unfold cK; have := ToP.Ssh_nonneg (δ / 2); positivity

section
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hgδ : g ≤ δ / 2) (hδ : 0 < δ) (hMc : 0 ≤ Mc)
include hs hg hg1 hgδ hδ hMc

/-- a decaying kernel of the height `i` applied to a family of bond fields of the height `i`. -/
theorem ker_NB {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) (k : Bo (side M i) → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hk : ∀ e, |k e| ≤ m * Real.exp (-δ * (dT (prj N i x) e.1 : ℝ))) {B : s.Om → Bf M i} {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ x μ, s.NB x (fun ω => B ω (prj N i x, μ)) β) :
    s.NB x (fun ω => ∑ e, (k e : ℂ) * B ω e) (9 * ToP.Ssh (δ / 2) * m * β) := by
  refine (lin hs univ (fun e => (k e : ℂ)) (f := fun e ω => B ω e) (fun e => lft hi e.1) x (B := β) fun e _ => ?_).mono (mul_le_mul_of_nonneg_right (ksum hg hg1 hgδ hδ hhi hi x hm k hk) hβ)
  have := hB (lft hi e.1) e.2
  rwa [prj_lft] at this

theorem HH_NB (K : GKer M N δ Mc) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {B : s.Om → Bf M i} {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ x μ, s.NB x (fun ω => B ω (prj N i x, μ)) β) (b : Bo (side M N)) :
    s.NB b.1 (fun ω => K.HH i (B ω) b) (cK δ Mc * β) :=
  ker_NB hs hg hg1 hgδ hδ hMc hhi hi b.1 (K.H i b) hMc (K.H_le i hi b) hβ hB

theorem dHH_NB (K : GKer M N δ Mc) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {B : s.Om → Bf M i} {β : ℝ} (hβ : 0 ≤ β) (hB : ∀ x μ, s.NB x (fun ω => B ω (prj N i x, μ)) β) (b : Bo (side M N)) (ν : Fin 3) :
    s.NB b.1 (fun ω => K.HH i (B ω) (b.1 + ev _ ν, b.2) - K.HH i (B ω) b) (cK δ Mc * (1 / 5) ^ (N - i) * β) := by
  have h5 : (1 / 5 : ℝ) ^ (N - i) * 5 ^ (N - i) = 1 := by rw [← mul_pow]; norm_num
  refine ((ker_NB hs hg hg1 hgδ hδ hMc hhi hi b.1 (fun e => K.H i (b.1 + ev _ ν, b.2) e - K.H i b e) (m := (1 / 5) ^ (N - i) * Mc) (by positivity) (fun e => ?_) hβ hB).congr fun ω => ?_).mono (le_of_eq ?_)
  · have := K.dH_le i hi b e ν
    calc |K.H i (b.1 + ev _ ν, b.2) e - K.H i b e| = (1 / 5 : ℝ) ^ (N - i) * (5 ^ (N - i) * |K.H i (b.1 + ev _ ν, b.2) e - K.H i b e|) := by rw [← mul_assoc, h5, one_mul]
      _ ≤ (1 / 5 : ℝ) ^ (N - i) * (Mc * Real.exp (-δ * (dT (prj N i b.1) e.1 : ℝ))) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · unfold GKer.HH
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  · unfold cK; ring

theorem HT_NB (K : GKer M N δ Mc) {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) {J : s.Om → Bf M N} {β : ℝ} (hβ : 0 ≤ β) (hJ : ∀ b, s.NB b.1 (fun ω => J ω b) β) (x : Si (side M N)) (μ : Fin 3) :
    s.NB x (fun ω => ∑ b', (K.H i b' (prj N i x, μ) : ℂ) * J ω b') (cK δ Mc * 125 ^ (N - i) * β) := by
  refine (lin hs univ (fun b' => (K.H i b' (prj N i x, μ) : ℂ)) (f := fun b' ω => J ω b') (fun b' => b'.1) x (B := β) fun b' _ => hJ b').mono (mul_le_mul_of_nonneg_right ?_ hβ)
  have h1 : ∀ b' : Bo (side M N), ‖(K.H i b' (prj N i x, μ) : ℂ)‖ * Real.exp (g * (1 / 5 : ℝ) ^ (N - h) * (dT x b'.1 : ℝ)) ≤ 3 * Mc * Real.exp (-(δ / 2) * (dT (prj N i x) (prj N i b'.1) : ℝ)) := by
    intro b'
    have h2 := exp_shift hg hg1 hhi hi x b'.1
    have h3 : ‖(K.H i b' (prj N i x, μ) : ℂ)‖ = |K.H i b' (prj N i x, μ)| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have h4 := K.H_le i hi b' (prj N i x, μ)
    rw [show NewLeanP5.dT (prj N i b'.1) (prj N i x, μ).1 = dT (prj N i x) (prj N i b'.1) from dT_comm _ _] at h4
    rw [h3]
    calc _ ≤ (Mc * Real.exp (-δ * (dT (prj N i x) (prj N i b'.1) : ℝ))) * (3 * Real.exp (g * (dT (prj N i x) (prj N i b'.1) : ℝ))) := mul_le_mul h4 h2 (Real.exp_pos _).le (by positivity)
      _ = 3 * Mc * (Real.exp (-δ * (dT (prj N i x) (prj N i b'.1) : ℝ)) * Real.exp (g * (dT (prj N i x) (prj N i b'.1) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_half hgδ _) (by positivity)
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_fibers (N := N) i]
  have h5 : ∀ y : Si (side M i), ∑ x' ∈ fib N i y, Real.exp (-(δ / 2) * (dT (prj N i x) (prj N i x') : ℝ)) = 125 ^ (N - i) * Real.exp (-(δ / 2) * (dT (prj N i x) y : ℝ)) := by
    intro y
    rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-(δ / 2) * (dT (prj N i x) y : ℝ))) fun x' hx' => by rw [mem_fib.1 hx'], Finset.sum_const, card_fib hi, nsmul_eq_mul]
    push_cast; rfl
  rw [Finset.sum_congr rfl fun y _ => h5 y, ← Finset.mul_sum]
  have := ToP.shell (cubesT (n := side M i)) (by positivity : 0 < δ / 2) (prj N i x)
  calc _ ≤ 3 * Mc * (((3 : ℕ) : ℝ) * (125 ^ (N - i) * ToP.Ssh (δ / 2))) := by gcongr
    _ = _ := by unfold cK; push_cast; ring

omit hs hg hg1 hgδ hδ hMc in
theorem DD_eq (K : GKer M N δ Mc) (J : Bf M N) (b : Bo (side M N)) : K.DD h J b =
    ∑ i ∈ Ico h N, ((1 / 5 : ℝ) ^ (N - (i + 1)) : ℝ) * K.HH (i + 1) (fun e => ∑ e', (K.C (i + 1) e e' : ℂ) * ∑ b', (K.H (i + 1) b' e' : ℂ) * J b') b := by
  unfold GKer.DD
  have e : Ioc h N = Ico (h + 1) (N + 1) := by ext i; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [e, ← Finset.sum_Ico_add' (fun i => ((1 / 5 : ℝ) ^ (N - i) : ℝ) * K.HH i (fun e => ∑ e', (K.C i e e' : ℂ) * ∑ b', (K.H i b' e' : ℂ) * J b') b) h N 1]

/-- the source `C Hᵀ J` of one height. -/
theorem CH_NB (K : GKer M N δ Mc) {i : ℕ} (hhi : h ≤ i) (hi : i < N) {J : s.Om → Bf M N} {β : ℝ} (hβ : 0 ≤ β) (hJ : ∀ b, s.NB b.1 (fun ω => J ω b) β) (x : Si (side M N)) (μ : Fin 3) :
    s.NB x (fun ω => (fun e => ∑ e', (K.C (i + 1) e e' : ℂ) * ∑ b', (K.H (i + 1) b' e' : ℂ) * J ω b') (prj N (i + 1) x, μ)) (cK δ Mc * (cK δ Mc * 125 ^ (N - (i + 1)) * β)) :=
  ker_NB hs hg hg1 hgδ hδ hMc (by omega) (by omega) x (K.C (i + 1) (prj N (i + 1) x, μ)) hMc (K.C_le i hi (prj N (i + 1) x, μ))
    (B := fun ω e' => ∑ b', (K.H (i + 1) b' e' : ℂ) * J ω b') (by have := cK_nonneg (δ := δ) hMc; positivity) fun x μ => HT_NB hs hg hg1 hgδ hδ hMc K (by omega) (by omega) hβ hJ x μ

theorem DD_NB (K : GKer M N δ Mc) {J : s.Om → Bf M N} {β : ℝ} (hβ : 0 ≤ β) (hJ : ∀ b, s.NB b.1 (fun ω => J ω b) β) (b : Bo (side M N)) :
    s.NB b.1 (fun ω => K.DD h (J ω) b) (cK δ Mc ^ 3 * 25 ^ (N - h) * β) := by
  have hc := cK_nonneg (δ := δ) hMc
  simp only [DD_eq]
  refine (Sys.NB.sum (Ico h N) (B := fun i => 25 ^ (N - (i + 1)) * (cK δ Mc ^ 3 * β)) fun i hi => ?_).mono ?_
  · obtain ⟨hhi, hiN⟩ := Finset.mem_Ico.1 hi
    refine ((HH_NB hs hg hg1 hgδ hδ hMc K (by omega) (by omega : i + 1 ≤ N) (by positivity) (CH_NB hs hg hg1 hgδ hδ hMc K hhi hiN hβ hJ) b).const_mul _).mono (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : (25 : ℝ) ^ (N - (i + 1)) = (1 / 5) ^ (N - (i + 1)) * 125 ^ (N - (i + 1)) := by rw [← mul_pow]; norm_num
    rw [this]; ring
  · rw [← Finset.sum_mul]
    calc _ ≤ 25 ^ (N - h) * (cK δ Mc ^ 3 * β) := mul_le_mul_of_nonneg_right (geo 25 (by norm_num) N h) (by positivity)
      _ = _ := by ring

theorem dDD_NB (K : GKer M N δ Mc) {J : s.Om → Bf M N} {β : ℝ} (hβ : 0 ≤ β) (hJ : ∀ b, s.NB b.1 (fun ω => J ω b) β) (b : Bo (side M N)) (ν : Fin 3) :
    s.NB b.1 (fun ω => K.DD h (J ω) (b.1 + ev _ ν, b.2) - K.DD h (J ω) b) (cK δ Mc ^ 3 * 5 ^ (N - h) * β) := by
  have hc := cK_nonneg (δ := δ) hMc
  simp only [DD_eq, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Sys.NB.sum (Ico h N) (B := fun i => 5 ^ (N - (i + 1)) * (cK δ Mc ^ 3 * β)) fun i hi => ?_).mono ?_
  · obtain ⟨hhi, hiN⟩ := Finset.mem_Ico.1 hi
    refine ((dHH_NB hs hg hg1 hgδ hδ hMc K (by omega) (by omega : i + 1 ≤ N) (by positivity) (CH_NB hs hg hg1 hgδ hδ hMc K hhi hiN hβ hJ) b ν).const_mul _).mono (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : (5 : ℝ) ^ (N - (i + 1)) = (1 / 5) ^ (N - (i + 1)) * (1 / 5) ^ (N - (i + 1)) * 125 ^ (N - (i + 1)) := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [this]; ring
  · rw [← Finset.sum_mul]
    calc _ ≤ 5 ^ (N - h) * (cK δ Mc ^ 3 * β) := mul_le_mul_of_nonneg_right (geo 5 (by norm_num) N h) (by positivity)
      _ = _ := by ring

/-- the scalar propagator applied to a family. -/
theorem SG_NB {C : ℝ} (S : SG M N h g C) {f : s.Om → Si (side M N) → ℂ} {β : ℝ} (hβ : 0 ≤ β) (hf : ∀ x, s.NB x (fun ω => f ω x) β) (x : Si (side M N)) :
    s.NB x (fun ω => ∑ x', (S.G x x' : ℂ) * f ω x') (C * 25 ^ (N - h) * β) ∧
    ∀ ν, s.NB x (fun ω => ∑ x', (S.G (x + ev _ ν) x' : ℂ) * f ω x' - ∑ x', (S.G x x' : ℂ) * f ω x') (C * 5 ^ (N - h) * β) := by
  constructor
  · refine (lin hs univ (fun x' => (S.G x x' : ℂ)) (f := fun x' ω => f ω x') (fun x' => x') x (B := β) fun x' _ => hf x').mono (mul_le_mul_of_nonneg_right ?_ hβ)
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact S.bd x
  · intro ν
    refine ((lin hs univ (fun x' => ((S.G (x + ev _ ν) x' - S.G x x' : ℝ) : ℂ)) (f := fun x' ω => f ω x') (fun x' => x') x (B := β) fun x' _ => hf x').congr fun ω => ?_).mono
      (mul_le_mul_of_nonneg_right ?_ hβ)
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x' _ => ?_
      push_cast; ring
    · simp only [Complex.norm_real, Real.norm_eq_abs]
      exact S.dbd x ν

end

end

end MiP
end PaperLean

end

/-! # Part F: the nonlinear terms -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc : ℝ}

/-! ## elementary bounds in the algebra -/

theorem expm {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (hB : B ≤ 1) : s.NB q (fun ω => Complex.exp (F ω) - 1) (2 * B) := by
  refine h.exp_sub_one.mono ?_
  have h0 := h.nonneg
  have h1 := Real.abs_exp_sub_one_le (x := B) (by rw [abs_of_nonneg h0]; exact hB)
  rw [abs_of_nonneg h0] at h1
  exact (le_abs_self _).trans h1

theorem expb {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (hB : B ≤ 1) : s.NB q (fun ω => Complex.exp (F ω)) 3 :=
  h.exp.mono ((Real.exp_le_exp.2 hB).trans exp1_le)

theorem imul {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s.NB q (fun ω => Complex.I * F ω) B :=
  (h.const_mul Complex.I).mono (le_of_eq (by simp))
theorem nimul {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s.NB q (fun ω => -Complex.I * F ω) B :=
  (h.const_mul (-Complex.I)).mono (le_of_eq (by simp))

/-- the unit of the finest lattice in the units of the height `h`. -/
def lu (N h : ℕ) : ℝ := (1 / 5 : ℝ) ^ (N - h)
theorem lu_pos : 0 < lu N h := by unfold lu; positivity
theorem lu_le : lu N h ≤ 1 := by unfold lu; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem lu_mul : lu N h * 5 ^ (N - h) = 1 := by unfold lu; rw [← mul_pow]; norm_num
theorem lu_sq : (1 / 25 : ℝ) ^ (N - h) = lu N h ^ 2 := by unfold lu; rw [← pow_mul, mul_comm, pow_mul]; norm_num
theorem lu25 : (25 : ℝ) ^ (N - h) = (5 ^ (N - h)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem pin_bd {κ : ℕ} (hκ : 1 ≤ κ) : 1 ≤ pin κ ∧ pin κ ≤ 2 := by
  have h1 : (1 / 25 : ℝ) ^ κ ≤ 1 / 25 := by
    calc (1 / 25 : ℝ) ^ κ ≤ (1 / 25 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hκ
      _ = 1 / 25 := by norm_num
  have h2 : (0 : ℝ) < (1 / 25 : ℝ) ^ κ := by positivity
  unfold pin
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

theorem pc_bd (hh : h < N) : lu N h ^ 2 ≤ pc N h ∧ pc N h ≤ 2 * lu N h ^ 2 := by
  have h1 := pin_bd (κ := N - h) (by omega)
  have h2 : 0 < lu N h ^ 2 := by have := lu_pos (N := N) (h := h); positivity
  unfold pc; rw [lu_sq]
  constructor <;> nlinarith

/-- a family of fields with bounds `c` in the units of the finest lattice: the field and its first differences. -/
structure Sb (N h : ℕ) (s : Sys (Si (side M N))) (ψ : s.Om → Sc M N) (c : ℝ) : Prop where
  f : ∀ x, s.NB x (fun ω => ψ ω x) (c * lu N h)
  d : ∀ x ν, s.NB x (fun ω => ψ ω (x + ev _ ν) - ψ ω x) (c * lu N h ^ 2)
structure Ab (N h : ℕ) (s : Sys (Si (side M N))) (α : s.Om → Bf M N) (c : ℝ) : Prop where
  f : ∀ b, s.NB b.1 (fun ω => α ω b) (c * lu N h)
  d : ∀ (b : Bo (side M N)) ν, s.NB b.1 (fun ω => α ω (b.1 + ev _ ν, b.2) - α ω b) (c * lu N h ^ 2)
def Zb (N h : ℕ) (s : Sys (Si (side M N))) (ζ : s.Om → Sc M h) (c : ℝ) : Prop := ∀ x, s.NB x (fun ω => ζ ω (prj N h x)) (c * lu N h)

theorem Ab.neg {α : s.Om → Bf M N} {c : ℝ} (hα : Ab N h s α c) : Ab N h s (fun ω => -α ω) c :=
  ⟨fun b => (hα.f b).neg, fun b ν => (hα.d b ν).neg.congr fun ω => by simp only [Pi.neg_apply]; ring⟩

section
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1)
include hs hg hg1

theorem mv1 {x x' : Si (side M N)} (hd : dT x x' ≤ 1) {F : s.Om → ℂ} {B : ℝ} (hF : s.NB x' F B) : s.NB x F (3 * B) :=
  (mv hs hg hg1 1 (by rw [one_mul]; exact hd.trans (Nat.one_le_pow _ _ (by norm_num))) hF).mono (le_of_eq (by ring))

theorem mvb (hhN : h ≤ N) {x x' : Si (side M N)} (hd : prj N h x' = prj N h x) {F : s.Om → ℂ} {B : ℝ} (hF : s.NB x' F B) : s.NB x F (3 * B) :=
  (mv hs hg hg1 1 (by rw [one_mul]; exact dT_fib hhN hd) hF).mono (le_of_eq (by ring))

theorem th_Ab {α : s.Om → Bf M N} {c : ℝ} (hc : 0 ≤ c) (hα : Ab N h s α c) (x : Si (side M N)) : s.NB x (fun ω => th N h (α ω) x) (216 * c) := by
  have h0 := lu_pos (N := N) (h := h)
  refine (th_NB hs hg hg1 (by positivity) hα.f x).mono (le_of_eq ?_)
  calc _ = 216 * c * (lu N h * 5 ^ (N - h)) := by ring
    _ = _ := by rw [lu_mul, mul_one]

/-- the covariant composed mean. -/
theorem mea_NB (hhN : h ≤ N) {α : s.Om → Bf M N} {ψ : s.Om → Sc M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : 1000 * c ≤ 1) (hα : Ab N h s α c) (hψ : ∀ x, s.NB x (fun ω => ψ ω x) (c * lu N h)) (x : Si (side M N)) :
    s.NB x (fun ω => mea N h (α ω) (ψ ω) (prj N h x)) (9 * c * lu N h) := by
  refine (mean_NB hhN (prj N h x) (B := 9 * c * lu N h) (f := fun x' ω => Complex.exp (Complex.I * th N h (α ω) x') * ψ ω x') fun x' hx' => ?_)
  have h1 := mvb hs hg hg1 hhN (mem_fib.1 hx') (th_Ab hs hg hg1 hc hα x')
  have h2 := mvb hs hg hg1 hhN (mem_fib.1 hx') (hψ x')
  refine ((expb (imul h1) (by linarith)).mul h2).mono (le_of_eq (by ring))

/-- the difference of the covariant and of the free Laplacian. -/
theorem lapdiff_NB {α : s.Om → Bf M N} {ψ : s.Om → Sc M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : 1000 * c ≤ 1) (hα : Ab N h s α c) (hψ : Sb N h s ψ c) (x : Si (side M N)) :
    s.NB x (fun ω => lapA 0 (ψ ω) x - lapA (α ω) (ψ ω) x) (189 * c ^ 2 * lu N h ^ 3) := by
  have h0 := lu_pos (N := N) (h := h)
  have h01 := lu_le (N := N) (h := h)
  have hcl : 1000 * (c * lu N h) ≤ 1 := by nlinarith
  have hcl2 : c * lu N h ^ 2 ≤ c * lu N h := by rw [sq, ← mul_assoc]; exact mul_le_of_le_one_right (by positivity) h01
  have hcl0 : 0 ≤ c * lu N h := by positivity
  have key : ∀ ν : Fin 3, s.NB x (fun ω => (Complex.exp (Complex.I * α ω (x, ν)) - 1) * ((ψ ω (x + ev _ ν) - ψ ω x) + (ψ ω x - ψ ω (x - ev _ ν))) +
      (Complex.exp (Complex.I * α ω (x - ev _ ν, ν)) * (Complex.exp (Complex.I * (α ω (x, ν) - α ω (x - ev _ ν, ν))) - 1) +
        (Complex.exp (Complex.I * α ω (x - ev _ ν, ν)) - 1) * (-(Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) - 1))) * ψ ω (x - ev _ ν)) (63 * c ^ 2 * lu N h ^ 3) := by
    intro ν
    have hx : dT x (x - ev _ ν) ≤ 1 := dT_ev1' x ν
    have a1 := expm (imul (hα.f (x, ν))) (by linarith)
    have a2 := hψ.d x ν
    have a3 : s.NB x (fun ω => ψ ω x - ψ ω (x - ev _ ν)) (3 * (c * lu N h ^ 2)) := (mv1 hs hg hg1 hx (hψ.d (x - ev _ ν) ν)).congr fun ω => by rw [sub_add_cancel]
    have a4 := mv1 hs hg hg1 hx (hα.f (x - ev _ ν, ν))
    have a5 : s.NB x (fun ω => α ω (x, ν) - α ω (x - ev _ ν, ν)) (3 * (c * lu N h ^ 2)) := (mv1 hs hg hg1 hx (hα.d (x - ev _ ν, ν) ν)).congr fun ω => by
      show _ = α ω (x - ev _ ν + ev _ ν, ν) - _
      rw [sub_add_cancel]
    have a6 := mv1 hs hg hg1 hx (hψ.f (x - ev _ ν))
    have b1 := expb (imul a4) (by linarith)
    have b2 := expm (imul a5) (by linarith)
    have b3 := expm (imul a4) (by linarith)
    have b4 := (expm (nimul a4) (by linarith)).neg
    refine ((a1.mul (a2.add a3)).add (((b1.mul b2).add (b3.mul b4)).mul a6)).mono ?_
    have h3 : 0 ≤ c ^ 2 * lu N h ^ 3 := by positivity
    have h4 : c * (c ^ 2 * lu N h ^ 3) * 1000 ≤ c ^ 2 * lu N h ^ 3 := by nlinarith
    -- 8 + 54 ... + 108 c
    nlinarith
  refine ((Sys.NB.sum univ (B := fun _ => 63 * c ^ 2 * lu N h ^ 3) fun ν _ => key ν).congr fun ω => ?_).mono (le_of_eq ?_)
  · unfold lapA
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have e1 : Complex.exp (Complex.I * (α ω (x, ν) - α ω (x - ev _ ν, ν))) = Complex.exp (Complex.I * α ω (x, ν)) * Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (Complex.I * α ω (x - ev _ ν, ν)) * Complex.exp (-Complex.I * α ω (x - ev _ ν, ν)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [e1]
    simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul]
    linear_combination (-(Complex.exp (Complex.I * α ω (x, ν)) - 1) * ψ ω (x - ev _ ν)) * e2
  · simp; ring

/-- the nonlinear part of the scalar equation. -/
def R1 [LamR] (h : ℕ) (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (x : Si (side M N)) : ℂ := A0 M N h ψ x - eqS h x₀ α ψ ψ' ζ x - (pc N h : ℂ) * ζ (prj N h x)

omit hs hg hg1 in
theorem A0_lap (φ : Si (side M N) → ℂ) (x : Si (side M N)) : A0 M N h φ x = lapA 0 φ x + (pc N h : ℂ) * ((1 / 125 : ℂ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), φ x') := by
  rw [A0_apply]; unfold lapA; simp

omit hs hg hg1 in
theorem R1_eq [LamR] (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (x : Si (side M N)) : R1 h x₀ α ψ ψ' ζ x =
    (lapA 0 ψ x - lapA α ψ x) + (pc N h : ℂ) * ((1 / 125 : ℂ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), (-(Complex.exp (Complex.I * (th N h α x' - th N h α x)) - 1)) * ψ x' +
      (Complex.exp (-Complex.I * th N h α x) - 1) * ζ (prj N h x)) - 4 * lamR * (ψ' x * ψ x - (x₀ : ℂ) ^ 2) * ψ x := by
  unfold R1 eqS
  rw [A0_lap]
  have e1 : ∑ x' ∈ fib N h (prj N h x), (-(Complex.exp (Complex.I * (th N h α x' - th N h α x)) - 1)) * ψ x' =
      ∑ x' ∈ fib N h (prj N h x), ψ x' - Complex.exp (-Complex.I * th N h α x) * ∑ x' ∈ fib N h (prj N h x), Complex.exp (Complex.I * th N h α x') * ψ x' := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have : Complex.exp (Complex.I * (th N h α x' - th N h α x)) = Complex.exp (-Complex.I * th N h α x) * Complex.exp (Complex.I * th N h α x') := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have e2 : mea N h α ψ (prj N h x) = (1 / 125 : ℂ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), Complex.exp (Complex.I * th N h α x') * ψ x' := rfl
  have e3 : ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) = (pc N h : ℂ) := rfl
  rw [e1, e2, e3]; ring

theorem cub_NB [LamR] {x₀ : ℝ} {ψ ψ' : s.Om → Sc M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : 1000 * c ≤ 1) (hx0 : 0 ≤ x₀) (hx : x₀ ≤ c * lu N h) (x : Si (side M N))
    (hψ : s.NB x (fun ω => ψ ω x) (c * lu N h)) (hψ' : s.NB x (fun ω => ψ' ω x) (c * lu N h)) :
    s.NB x (fun ω => 4 * lamR * (ψ' ω x * ψ ω x - (x₀ : ℂ) ^ 2) * ψ ω x) (lamHi * c ^ 2 * lu N h ^ 3) := by
  have h0 := lu_pos (N := N) (h := h)
  have b1 : s.NB x (fun _ => (x₀ : ℂ) ^ 2) ((c * lu N h) ^ 2) := (Sys.NB.const x ((x₀ : ℂ) ^ 2)).mono (by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; gcongr)
  refine (((((hψ'.mul hψ).sub b1).const_mul (4 * (lamR : ℂ)))).mul hψ).mono ?_
  have e4 : ‖(4 * (lamR : ℂ) : ℂ)‖ = 4 * lamR := by
    rw [show (4 * (lamR : ℂ) : ℂ) = ((4 * lamR : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) lamR_pos.le)]
  rw [e4]
  have h3 : 0 ≤ c ^ 2 * lu N h ^ 3 := by positivity
  have h4 : c * (lamHi * (c ^ 2 * lu N h ^ 3)) ≤ 1 * (lamHi * (c ^ 2 * lu N h ^ 3)) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg lamHi_pos.le h3)
  have h5 : 8 * lamR * (c * (c ^ 2 * lu N h ^ 3)) ≤ lamHi * (c * (c ^ 2 * lu N h ^ 3)) := mul_le_mul_of_nonneg_right le_lamHi (mul_nonneg hc h3)
  linarith

theorem R1_NB [LamR] (hhN : h < N) {x₀ : ℝ} {α : s.Om → Bf M N} {ψ ψ' : s.Om → Sc M N} {ζ : s.Om → Sc M h} {c : ℝ} (hc : 0 ≤ c) (hc1 : 1000 * c ≤ 1) (hx0 : 0 ≤ x₀) (hx : x₀ ≤ c * lu N h)
    (hα : Ab N h s α c) (hψ : Sb N h s ψ c) (hψ' : Sb N h s ψ' c) (hζ : Zb N h s ζ c) (x : Si (side M N)) :
    s.NB x (fun ω => R1 h x₀ (α ω) (ψ ω) (ψ' ω) (ζ ω) x) (12000 * (lamHi * c ^ 2) * lu N h ^ 3) := by
  have h0 := lu_pos (N := N) (h := h)
  have hp := pc_bd hhN
  have t0 := th_Ab hs hg hg1 hc hα x
  have a1 : s.NB x (fun ω => (1 / 125 : ℂ) ^ (N - h) * ∑ x' ∈ fib N h (prj N h x), (-(Complex.exp (Complex.I * (th N h (α ω) x' - th N h (α ω) x)) - 1)) * ψ ω x') (5184 * c ^ 2 * lu N h) := by
    refine mean_NB hhN.le (prj N h x) (f := fun x' ω => (-(Complex.exp (Complex.I * (th N h (α ω) x' - th N h (α ω) x)) - 1)) * ψ ω x') fun x' hx' => ?_
    have t1 := mvb hs hg hg1 hhN.le (mem_fib.1 hx') (th_Ab hs hg hg1 hc hα x')
    have t2 := mvb hs hg hg1 hhN.le (mem_fib.1 hx') (hψ.f x')
    refine ((expm (imul (t1.sub t0)) (by linarith)).neg.mul t2).mono (le_of_eq (by ring))
  have a2 := (expm (nimul t0) (by linarith)).mul (hζ x)
  simp only [R1_eq]
  refine (((lapdiff_NB hs hg hg1 hc hc1 hα hψ x).add ((a1.add a2).const_mul (pc N h : ℂ))).sub (cub_NB hs hg hg1 hc hc1 hx0 hx x (hψ.f x) (hψ'.f x))).mono ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  have h2 : pc N h * (5184 * c ^ 2 * lu N h + 2 * (216 * c) * (c * lu N h)) ≤ 2 * lu N h ^ 2 * (5184 * c ^ 2 * lu N h + 2 * (216 * c) * (c * lu N h)) := mul_le_mul_of_nonneg_right hp.2 (by positivity)
  have h3 : 0 ≤ c ^ 2 * lu N h ^ 3 := by positivity
  have h4 : c ^ 2 * lu N h ^ 3 ≤ lamHi * (c ^ 2 * lu N h ^ 3) := le_mul_of_one_le_left h3 one_le_lamHi
  nlinarith

/-- the current. -/
theorem curJ_NB (hhN : h < N) {F : s.Om → FF M N} {ζ ζ' : s.Om → Sc M h} {c : ℝ} (hc : 0 ≤ c) (hc1 : 1000 * c ≤ 1)
    (hα : Ab N h s (fun ω => (F ω).α) c) (hψ : Sb N h s (fun ω => (F ω).ψ) c) (hψ' : Sb N h s (fun ω => (F ω).ψ') c) (hζ : Zb N h s ζ c) (hζ' : Zb N h s ζ' c) (e : Bo (side M N)) :
    s.NB e.1 (fun ω => curJ h (F ω) (ζ ω) (ζ' ω) e) (2000000 * c ^ 2 * lu N h ^ 3) := by
  have h0 := lu_pos (N := N) (h := h)
  have h01 := lu_le (N := N) (h := h)
  have hp := pc_bd hhN
  have hcl : 1000 * (c * lu N h) ≤ 1 := by nlinarith
  have hcl0 : 0 ≤ c * lu N h := by positivity
  -- the kinetic part
  have k1 : ∀ (φ : s.Om → Sc M N) (β : s.Om → Bf M N), Sb N h s φ c → s.NB e.1 (fun ω => β ω e) (c * lu N h) →
      s.NB e.1 (fun ω => (Complex.exp (Complex.I * β ω e) - 1) * φ ω (e.1 + ev _ e.2) + (φ ω (e.1 + ev _ e.2) - φ ω e.1)) (2 * c * lu N h ^ 2) := by
    intro φ β hφ hβ
    refine (((expm (imul hβ) (by linarith)).mul (mv1 hs hg hg1 (dT_ev1 e.1 e.2) (hφ.f _))).add (hφ.d e.1 e.2)).mono ?_
    have : 0 ≤ c * lu N h ^ 2 := by positivity
    nlinarith
  have k2 := (((hψ'.f e.1).mul (k1 _ _ hψ (hα.f e))).sub ((hψ.f e.1).mul (k1 _ (fun ω => -(F ω).α) hψ' (hα.neg.f e)))).const_mul (1 / (2 * Complex.I))
  -- the averaging part
  have r1 : ∀ x, s.NB x (fun ω => (ζ' ω (prj N h x) - mea N h (-(F ω).α) (F ω).ψ' (prj N h x)) * Complex.exp (Complex.I * th N h (F ω).α x) * (F ω).ψ x -
      (ζ ω (prj N h x) - mea N h (F ω).α (F ω).ψ (prj N h x)) * Complex.exp (-Complex.I * th N h (F ω).α x) * (F ω).ψ' x) (60 * c ^ 2 * lu N h ^ 2) := by
    intro x
    have t0 := th_Ab hs hg hg1 hc hα x
    have m1 := mea_NB hs hg hg1 hhN.le hc hc1 hα hψ.f x
    have m2 := mea_NB hs hg hg1 hhN.le hc hc1 hα.neg hψ'.f x
    refine ((((hζ' x).sub m2).mul (expb (imul t0) (by linarith))).mul (hψ.f x) |>.sub ((((hζ x).sub m1).mul (expb (nimul t0) (by linarith))).mul (hψ'.f x))).mono (le_of_eq (by ring))
  have r2 := (lin hs univ (fun x => th N h (Pi.single e 1) x) (fun x => x) e.1 fun x _ => r1 x).mono (mul_le_mul_of_nonneg_right (th_col (h := h) hg hg1 e) (by positivity))
  refine ((k2.add (r2.const_mul ((pc N h : ℂ) / (2 * Complex.I)))).congr fun ω => ?_).mono ?_
  · unfold curJ
    have e3 : ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) = (pc N h : ℂ) := rfl
    rw [e3]
    congr 1
    congr 1
    simp only [Pi.neg_apply]
    have : Complex.exp (-Complex.I * (F ω).α e) = Complex.exp (Complex.I * -(F ω).α e) := by congr 1; ring
    rw [this]; ring
  · have n1 : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by simp
    have n2 : ‖((pc N h : ℂ) / (2 * Complex.I) : ℂ)‖ = pc N h / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]; simp
    rw [n1, n2]
    have h5 : (27000 * 5 ^ (N - h)) * (60 * c ^ 2 * lu N h ^ 2) = 1620000 * c ^ 2 * lu N h := by
      calc _ = 1620000 * c ^ 2 * lu N h * (lu N h * 5 ^ (N - h)) := by ring
        _ = _ := by rw [lu_mul, mul_one]
    rw [h5]
    have h2 : pc N h / 2 * (1620000 * c ^ 2 * lu N h) ≤ lu N h ^ 2 * (1620000 * c ^ 2 * lu N h) := mul_le_mul_of_nonneg_right (by linarith [hp.2]) (by positivity)
    have h3 : 0 ≤ c ^ 2 * lu N h ^ 3 := by positivity
    nlinarith

end

end

end MiP
end PaperLean

end

/-! # Part G: averages of the gauge operator, conjugation, holomorphy -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {δ Mc : ℝ}

/-! ## linearity of the averages; the averages of the gauge operator -/

theorem Qb_zero_of {j : ℕ} (hj : j ≤ N) {α : Bf M N} (h0 : Qb N j α = 0) : ∀ i, i ≤ j → Qb N i α = 0 := by
  intro i hi
  induction hk : j - i generalizing i with
  | zero => have : i = j := by omega
            subst this; exact h0
  | succ k ih =>
    funext b
    have h1 := ih (i + 1) (by omega) (by omega)
    rw [← Prod.mk.eta (p := b), Qb_lt' (by omega : i < N), h1]
    simp

def QbL (N : ℕ) {i : ℕ} (hi : i ≤ N) : Bf M N →ₗ[ℂ] Bf M i where
  toFun := Qb N i
  map_add' α β := by
    funext b
    rw [← Prod.mk.eta (p := b), Pi.add_apply, Qb_eq hi, Qb_eq hi, Qb_eq hi, ← mul_add, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c α := by
    funext b
    rw [← Prod.mk.eta (p := b), Pi.smul_apply, Qb_eq hi, Qb_eq hi]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem Qb_HH (K : GKer M N δ Mc) {i : ℕ} (hi : i ≤ N) (B : Bf M i) : Qb N i (K.HH i B) = B := by
  have e1 : K.HH i B = ∑ e, B e • (fun b => (K.H i b e : ℂ)) := by
    funext b
    unfold GKer.HH
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have e2 : Qb N i (K.HH i B) = QbL N hi (K.HH i B) := rfl
  rw [e2, e1, map_sum]
  funext b
  rw [Finset.sum_apply]
  have e3 : ∀ e, (QbL N hi (B e • fun b => (K.H i b e : ℂ))) b = if b = e then B e else 0 := by
    intro e
    rw [map_smul, Pi.smul_apply]
    have : QbL N hi (fun b => (K.H i b e : ℂ)) = Pi.single e 1 := (K.lan i hi e).avg
    rw [this, Pi.single_apply]; split_ifs <;> simp
  simp [e3]

theorem qbar_C (K : GKer M N δ Mc) {i : ℕ} (hi : i < N) (Y : Bf M (i + 1)) : qbar (n := side M i) (fun e => ∑ e', (K.C (i + 1) e e' : ℂ) * Y e') = 0 := by
  funext b
  have h1 : ∀ e', (1 / 625 : ℂ) * ∑ t : Offs, ∑ s ∈ range 5, (K.C (i + 1) (pt (n := side M i) b.1 t + s • ev (5 * side M i) b.2, b.2) e' : ℂ) = 0 := fun e' => congrFun (K.C_avg i hi e') b
  unfold qbar
  have h2 : ∑ t : Offs, ∑ s ∈ range 5, ∑ e', (K.C (i + 1) (pt (n := side M i) b.1 t + s • ev (5 * side M i) b.2, b.2) e' : ℂ) * Y e' =
      ∑ e', (∑ t : Offs, ∑ s ∈ range 5, (K.C (i + 1) (pt (n := side M i) b.1 t + s • ev (5 * side M i) b.2, b.2) e' : ℂ)) * Y e' := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun t _ => Finset.sum_comm, Finset.sum_comm]
  refine (congrArg ((1 / 625 : ℂ) * ·) h2).trans ?_
  simp only [Finset.mul_sum (s := (univ : Finset (Bo (side M (i + 1)))))]
  refine Finset.sum_eq_zero fun e' _ => ?_
  rw [← mul_assoc, h1, zero_mul]

theorem Qb_DD (K : GKer M N δ Mc) (hh : h ≤ N) (J : Bf M N) : Qb N h (K.DD h J) = 0 := by
  have e1 : K.DD h J = ∑ i ∈ Ico h N, (((1 / 5 : ℝ) ^ (N - (i + 1)) : ℝ) : ℂ) • K.HH (i + 1) (fun e => ∑ e', (K.C (i + 1) e e' : ℂ) * ∑ b', (K.H (i + 1) b' e' : ℂ) * J b') := by
    funext b; rw [DD_eq, Finset.sum_apply]; rfl
  have e2 : Qb N h (K.DD h J) = QbL N hh (K.DD h J) := rfl
  rw [e2, e1, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨hhi, hiN⟩ := Finset.mem_Ico.1 hi
  rw [map_smul]
  have : QbL N hh (K.HH (i + 1) (fun e => ∑ e', (K.C (i + 1) e e' : ℂ) * ∑ b', (K.H (i + 1) b' e' : ℂ) * J b')) = 0 := by
    refine Qb_zero_of (j := i) hiN.le ?_ h hhi
    rw [Qb_lt hiN, Qb_HH K (by omega)]
    exact qbar_C K hiN _
  rw [this, smul_zero]

theorem Qb_crit (K : GKer M N δ Mc) (hh : h ≤ N) (a : Bf M h) (J : Bf M N) : Qb N h (fun b => K.HH h a b - K.DD h J b) = a := by
  have : Qb N h (fun b => K.HH h a b - K.DD h J b) = QbL N hh (K.HH h a) - QbL N hh (K.DD h J) := by
    rw [← map_sub]; rfl
  rw [this]
  show Qb N h (K.HH h a) - Qb N h (K.DD h J) = a
  rw [Qb_HH K hh, Qb_DD K hh, sub_zero]

theorem HH_top (K : GKer M N δ Mc) (B : Bf M N) : K.HH N B = B := by
  have := Qb_HH K le_rfl B
  rwa [Qb_self] at this

/-! ## complex conjugation -/

/-- the conjugate of a function. -/
def cj {X : Type} (f : X → ℂ) : X → ℂ := fun x => (starRingEnd ℂ) (f x)
theorem cj_apply {X : Type} (f : X → ℂ) (x : X) : cj f x = (starRingEnd ℂ) (f x) := rfl

theorem cj_exp (a : ℂ) : (starRingEnd ℂ) (Complex.exp (Complex.I * a)) = Complex.exp (-Complex.I * (starRingEnd ℂ) a) := by
  rw [← Complex.exp_conj]; simp
theorem cj_exp' (a : ℂ) : (starRingEnd ℂ) (Complex.exp (-Complex.I * a)) = Complex.exp (Complex.I * (starRingEnd ℂ) a) := by
  rw [← Complex.exp_conj]; simp
theorem cj_ofNat (n : ℕ) [n.AtLeastTwo] : (starRingEnd ℂ) (ofNat(n) : ℂ) = ofNat(n) := Complex.conj_ofNat n

theorem exn (a : ℂ) : Complex.exp (Complex.I * -a) = Complex.exp (-Complex.I * a) := by congr 1; ring
theorem exn' (a : ℂ) : Complex.exp (-Complex.I * -a) = Complex.exp (Complex.I * a) := by congr 1; ring

theorem Qb_cj {i : ℕ} (hi : i ≤ N) (α : Bf M N) : Qb N i (cj α) = cj (Qb N i α) := by
  funext b
  rw [cj_apply, ← Prod.mk.eta (p := b), Qb_eq hi, Qb_eq hi]
  simp only [cj_apply, map_sum, map_mul, map_pow, map_div₀, map_one, cj_ofNat]

theorem trS_cj (i : ℕ) (c : Bf M (i + 1)) (y : Si (side M i)) (t : Offs) : trS i (cj c) y t = (starRingEnd ℂ) (trS i c y t) := by
  rw [trS_eq, trS_eq]; simp only [map_add, map_sum, cj_apply]

theorem twS_cj (i : ℕ) (c : Bf M (i + 1)) (z : Si (side M (i + 1))) : twS i (cj c) z = (starRingEnd ℂ) (twS i c z) := by
  rw [twS_eq, twS_eq]; simp only [trS_cj, map_sum, map_sub, map_mul, map_div₀, map_one, cj_ofNat]

theorem th_cj (α : Bf M N) (x : Si (side M N)) : th N h (cj α) x = (starRingEnd ℂ) (th N h α x) := by
  rw [th_eq, th_eq, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Qb_cj (by have := Finset.mem_Ico.1 hi; omega), twS_cj]; simp only [map_mul, map_pow, cj_ofNat]

theorem trS_neg (i : ℕ) (c : Bf M (i + 1)) (y : Si (side M i)) (t : Offs) : trS i (-c) y t = -trS i c y t := by
  rw [trS_eq, trS_eq]; simp only [Pi.neg_apply, Finset.sum_neg_distrib]; ring
theorem twS_neg (i : ℕ) (c : Bf M (i + 1)) (z : Si (side M (i + 1))) : twS i (-c) z = -twS i c z := by
  rw [twS_eq, twS_eq]; simp only [trS_neg, Finset.sum_neg_distrib]; ring
theorem th_neg (α : Bf M N) (x : Si (side M N)) : th N h (-α) x = -th N h α x := by
  rw [th_eq, th_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : Qb N (i + 1) (-α) = -Qb N (i + 1) α := map_neg (QbL N (by have := Finset.mem_Ico.1 hi; omega : i + 1 ≤ N)) α
  rw [this, twS_neg]; ring

theorem th_single_cj (e : Bo (side M N)) (x : Si (side M N)) : (starRingEnd ℂ) (th N h (Pi.single e 1) x) = th N h (Pi.single e 1) x := by
  rw [← th_cj]
  congr 1
  funext b; rw [cj_apply, Pi.single_apply]; split_ifs <;> simp

theorem mea_cj (α : Bf M N) (ψ : Sc M N) (y : Si (side M h)) : (starRingEnd ℂ) (mea N h α ψ y) = mea N h (-cj α) (cj ψ) y := by
  unfold mea
  rw [map_mul, map_sum]
  congr 1
  · simp only [map_pow, map_div₀, map_one, cj_ofNat]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, cj_exp, th_neg, th_cj, cj_apply, exn]


theorem lapA_cj {n : ℕ} (α : Bo n → ℂ) (ψ : Si n → ℂ) (x : Si n) : (starRingEnd ℂ) (lapA α ψ x) = lapA (-cj α) (cj ψ) x := by
  unfold lapA
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [map_sub, map_mul, cj_exp, cj_exp', cj_apply, Pi.neg_apply, cj_ofNat, exn, exn']

theorem A0_cj (φ : Sc M N) (x : Si (side M N)) : (starRingEnd ℂ) (A0 M N h φ x) = A0 M N h (cj φ) x := by
  rw [A0_apply, A0_apply]
  simp only [map_sum, cj_apply, map_add, map_sub, map_mul, map_pow, map_div₀, map_one, cj_ofNat, Complex.conj_ofReal]

theorem R1_cj [LamR] (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (x : Si (side M N)) :
    (starRingEnd ℂ) (R1 h x₀ α ψ ψ' ζ x) = R1 h x₀ (-cj α) (cj ψ) (cj ψ') (cj ζ) x := by
  unfold R1 eqS
  simp only [map_sub, map_add, map_mul, A0_cj, lapA_cj, mea_cj, cj_exp', Complex.conj_ofReal, map_pow, map_div₀, map_one, cj_ofNat, th_neg, th_cj, cj_apply, exn']

theorem curJ_cj (F : FF M N) (ζ ζ' : Sc M h) (e : Bo (side M N)) :
    (starRingEnd ℂ) (curJ h F ζ ζ' e) = curJ h ⟨cj F.ψ', cj F.ψ, cj F.α⟩ (cj ζ') (cj ζ) e := by
  unfold curJ
  simp only [map_add, map_mul, map_sub, map_sum, map_div₀, map_one, Complex.conj_I, Complex.conj_ofReal, cj_ofNat, th_single_cj, mea_cj, cj_exp, cj_exp', th_cj]
  have e1 : cj (-F.α) = -cj F.α := by funext b; simp [cj_apply]
  rw [e1, neg_neg]
  simp only [cj_apply]
  have e2 : ∀ a b p : ℂ, ∀ f g : Si (side M N) → ℂ, (∀ x, g x = -f x) → 1 / (2 * -Complex.I) * (a - b) + p / (2 * -Complex.I) * ∑ x, f x = 1 / (2 * Complex.I) * (b - a) + p / (2 * Complex.I) * ∑ x, g x := by
    intro a b p f g hfg
    simp only [hfg, Finset.sum_neg_distrib, mul_neg, div_neg, neg_mul]
    ring
  have e3 : Complex.exp (-Complex.I * (starRingEnd ℂ) (F.α e)) = Complex.exp (Complex.I * -(starRingEnd ℂ) (F.α e)) := (exn _).symm
  refine e2 _ _ _ _ _ fun x => ?_
  ring

theorem HH_cj (K : GKer M N δ Mc) (i : ℕ) (B : Bf M i) (b : Bo (side M N)) : (starRingEnd ℂ) (K.HH i B b) = K.HH i (cj B) b := by
  unfold GKer.HH; simp [map_sum, cj_apply]

theorem DD_cj (K : GKer M N δ Mc) (J : Bf M N) (b : Bo (side M N)) : (starRingEnd ℂ) (K.DD h J b) = K.DD h (cj J) b := by
  unfold GKer.DD
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, HH_cj, Complex.conj_ofReal]
  congr 2
  funext e; simp [map_sum, cj_apply]

/-! ## holomorphy in the fields -/

theorem Qb_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : ℕ} (hi : i ≤ N) {α : E → Bf M N} (hα : Differentiable ℂ α) (b : Bo (side M i)) : Differentiable ℂ fun p => Qb N i (α p) b := by
  have : (fun p => Qb N i (α p) b) = fun p => (1 / 625 : ℂ) ^ (N - i) * ∑ x ∈ fib N i b.1, ∑ j ∈ range (5 ^ (N - i)), α p (x + j • ev _ b.2, b.2) := by
    funext p; exact Qb_eq hi (α p) b.1 b.2
  rw [this]; fun_prop

theorem trS_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : ℕ} {c : E → Bf M (i + 1)} (hc : ∀ b, Differentiable ℂ fun p => c p b) (y : Si (side M i)) (t : Offs) : Differentiable ℂ fun p => trS i (c p) y t := by
  simp only [trS_eq]; fun_prop

theorem th_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : E → Bf M N} (hα : Differentiable ℂ α) (x : Si (side M N)) : Differentiable ℂ fun p => th N h (α p) x := by
  simp only [th_eq]
  refine Differentiable.fun_sum fun i hi => ?_
  have h1 := trS_diff (c := fun p => Qb N (i + 1) (α p)) fun b => Qb_diff (by have := Finset.mem_Ico.1 hi; omega) hα b
  simp only [twS_eq]; fun_prop

theorem mea_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : E → Bf M N} (hα : Differentiable ℂ α) {ψ : E → Sc M N} (hψ : Differentiable ℂ ψ) (y : Si (side M h)) :
    Differentiable ℂ fun p => mea N h (α p) (ψ p) y := by
  have h1 := fun x => th_diff (h := h) hα x
  unfold mea; fun_prop

theorem R1_diff [LamR] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x₀ : ℝ) {α : E → Bf M N} (hα : Differentiable ℂ α) {ψ ψ' : E → Sc M N} (hψ : Differentiable ℂ ψ) (hψ' : Differentiable ℂ ψ')
    {ζ : E → Sc M h} (hζ : Differentiable ℂ ζ) (x : Si (side M N)) : Differentiable ℂ fun p => R1 h x₀ (α p) (ψ p) (ψ' p) (ζ p) x := by
  have h1 := th_diff (h := h) hα x
  have h2 := mea_diff (h := h) hα hψ (prj N h x)
  unfold R1 eqS lapA
  simp only [A0_apply]
  fun_prop

theorem curJ_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : E → Bf M N} (hα : Differentiable ℂ α) {ψ ψ' : E → Sc M N} (hψ : Differentiable ℂ ψ) (hψ' : Differentiable ℂ ψ')
    {ζ ζ' : E → Sc M h} (hζ : Differentiable ℂ ζ) (hζ' : Differentiable ℂ ζ') (e : Bo (side M N)) : Differentiable ℂ fun p => curJ h ⟨ψ p, ψ' p, α p⟩ (ζ p) (ζ' p) e := by
  unfold curJ
  refine Differentiable.fun_add (by fun_prop) (Differentiable.const_mul (Differentiable.fun_sum fun x _ => ?_) _)
  have h1 := th_diff (h := h) hα x
  have h2 := mea_diff (h := h) hα hψ (prj N h x)
  have h3 := mea_diff (h := h) (α := fun p => -α p) hα.neg hψ' (prj N h x)
  have h4 : Differentiable ℂ fun p => ζ p (prj N h x) := by fun_prop
  have h5 : Differentiable ℂ fun p => ζ' p (prj N h x) := by fun_prop
  have h6 : Differentiable ℂ fun p => ψ p x := by fun_prop
  have h7 : Differentiable ℂ fun p => ψ' p x := by fun_prop
  exact (((h5.sub h3).mul (h1.const_mul _).cexp).mul h6 |>.sub (((h4.sub h2).mul (h1.const_mul _).cexp).mul h7)).const_mul _

theorem DD_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : GKer M N δ Mc) {J : E → Bf M N} (hJ : ∀ b, Differentiable ℂ fun p => J p b) (b : Bo (side M N)) : Differentiable ℂ fun p => K.DD h (J p) b := by
  unfold GKer.DD GKer.HH; fun_prop

end

end MiP
end PaperLean

end

/-! # Part H: the critical equations as a fixed point -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc : ℝ}

/-! ## the spaces of fields and of data, their norms -/

abbrev Vc (M N : ℕ) := Sc M N × Sc M N × Bf M N
abbrev Dc (M h : ℕ) := Sc M h × Sc M h × Bf M h

def toF (v : Vc M N) : FF M N := ⟨v.1, v.2.1, v.2.2⟩
def ofF (F : FF M N) : Vc M N := (F.ψ, F.ψ', F.α)
theorem toF_ofF (F : FF M N) : toF (ofF F) = F := rfl
theorem ofF_toF (v : Vc M N) : ofF (toF v) = v := rfl

inductive JV (n : ℕ)
  | ψ (x : Si n) | ψ' (x : Si n) | dψ (x : Si n) (ν : Fin 3) | dψ' (x : Si n) (ν : Fin 3) | α (b : Bo n) | dα (b : Bo n) (ν : Fin 3)

def EV : JV (side M N) → Vc M N →ₗ[ℂ] ℂ
  | .ψ x => { toFun := fun v => v.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | .ψ' x => { toFun := fun v => v.2.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | .dψ x ν => { toFun := fun v => v.1 (x + ev _ ν) - v.1 x, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp; ring }
  | .dψ' x ν => { toFun := fun v => v.2.1 (x + ev _ ν) - v.2.1 x, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp; ring }
  | .α b => { toFun := fun v => v.2.2 b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | .dα b ν => { toFun := fun v => v.2.2 (b.1 + ev _ ν, b.2) - v.2.2 b, map_add' := fun _ _ => by simp; ring, map_smul' := fun _ _ => by simp; ring }

def nV (M N h : ℕ) [NeZero M] : Nrm (Si (side M N)) (Vc M N) where
  J := JV (side M N)
  E := EV
  pos := fun j => match j with | .ψ x => x | .ψ' x => x | .dψ x _ => x | .dψ' x _ => x | .α b => b.1 | .dα b _ => b.1
  scl := fun j => match j with | .ψ _ => lu N h | .ψ' _ => lu N h | .dψ _ _ => lu N h ^ 2 | .dψ' _ _ => lu N h ^ 2 | .α _ => lu N h | .dα _ _ => lu N h ^ 2

inductive JD (n : ℕ)
  | ζ (x : Si n) | ζ' (x : Si n) | a (x : Si n) (μ : Fin 3)

def nD (M N h : ℕ) [NeZero M] : Nrm (Si (side M N)) (Dc M h) where
  J := JD (side M N)
  E := fun j => match j with
    | .ζ x => { toFun := fun v => v.1 (prj N h x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    | .ζ' x => { toFun := fun v => v.2.1 (prj N h x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    | .a x μ => { toFun := fun v => v.2.2 (prj N h x, μ), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  pos := fun j => match j with | .ζ x => x | .ζ' x => x | .a x _ => x
  scl := fun _ => lu N h

def nX (M N h : ℕ) [NeZero M] : Nrm (Si (side M N)) (Vc M N × Dc M h) where
  J := JV (side M N) ⊕ JD (side M N)
  E := fun j => match j with
    | .inl j => ((nV M N h).E j).comp (LinearMap.fst ℂ _ _)
    | .inr j => ((nD M N h).E j).comp (LinearMap.snd ℂ _ _)
  pos := fun j => match j with | .inl j => (nV M N h).pos j | .inr j => (nD M N h).pos j
  scl := fun j => match j with | .inl j => (nV M N h).scl j | .inr j => (nD M N h).scl j

theorem nV_scl (j : (nV M N h).J) : 0 ≤ (nV M N h).scl j ∧ (nV M N h).scl j ≤ 1 := by
  have h0 := lu_pos (N := N) (h := h)
  have h1 := lu_le (N := N) (h := h)
  have h2 : lu N h ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  rcases j with _ | _ | _ | _ | _ | _ <;> exact ⟨by simp only [nV]; positivity, by first | exact h1 | exact h2⟩
theorem nD_scl (j : (nD M N h).J) : 0 ≤ (nD M N h).scl j := (lu_pos (N := N) (h := h)).le
theorem nX_scl (j : (nX M N h).J) : 0 ≤ (nX M N h).scl j := by
  rcases j with j | j
  · exact (nV_scl j).1
  · exact nD_scl j

theorem nV_iff {v : s.Om → Vc M N} {c : ℝ} : (nV M N h).N s v c ↔ Sb N h s (fun ω => (v ω).1) c ∧ Sb N h s (fun ω => (v ω).2.1) c ∧ Ab N h s (fun ω => (v ω).2.2) c := by
  constructor
  · intro H
    exact ⟨⟨fun x => H (.ψ x), fun x ν => H (.dψ x ν)⟩, ⟨fun x => H (.ψ' x), fun x ν => H (.dψ' x ν)⟩, ⟨fun b => H (.α b), fun b ν => H (.dα b ν)⟩⟩
  · rintro ⟨h1, h2, h3⟩ j
    rcases j with x | x | ⟨x, ν⟩ | ⟨x, ν⟩ | b | ⟨b, ν⟩
    · exact h1.f x
    · exact h2.f x
    · exact h1.d x ν
    · exact h2.d x ν
    · exact h3.f b
    · exact h3.d b ν

theorem nD_iff {d : s.Om → Dc M h} {c : ℝ} : (nD M N h).N s d c ↔ Zb N h s (fun ω => (d ω).1) c ∧ Zb N h s (fun ω => (d ω).2.1) c ∧ ∀ x μ, s.NB x (fun ω => (d ω).2.2 (prj N h x, μ)) (c * lu N h) := by
  constructor
  · intro H
    exact ⟨fun x => H (.ζ x), fun x => H (.ζ' x), fun x μ => H (.a x μ)⟩
  · rintro ⟨h1, h2, h3⟩ j
    rcases j with x | x | ⟨x, μ⟩
    · exact h1 x
    · exact h2 x
    · exact h3 x μ

theorem nX_iff {X : s.Om → Vc M N × Dc M h} {c : ℝ} : (nX M N h).N s X c ↔ (nV M N h).N s (fun ω => (X ω).1) c ∧ (nD M N h).N s (fun ω => (X ω).2) c :=
  ⟨fun H => ⟨fun j => H (.inl j), fun j => H (.inr j)⟩, fun H j => match j with | .inl j => H.1 j | .inr j => H.2 j⟩

theorem nV_sep (v : Vc M N) (B : ℝ) (hB : 0 ≤ B) (H : ∀ j, ‖(nV M N h).E j v‖ ≤ B) : ‖v‖ ≤ B := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hB).2 fun x => H (.ψ x)) (max_le ((pi_norm_le_iff_of_nonneg hB).2 fun x => H (.ψ' x)) ((pi_norm_le_iff_of_nonneg hB).2 fun b => H (.α b)))

theorem dbd_iff {ζ ζ' : s.Om → Sc M h} {a : s.Om → Bf M h} {τ : ℝ} : DBd N h s ζ ζ' a τ ↔ (nD M N h).N s (fun ω => (ζ ω, ζ' ω, a ω)) τ := by
  rw [nD_iff]
  exact ⟨fun H => ⟨H.ζ_le, H.ζ'_le, H.a_le⟩, fun H => ⟨H.1, H.2.1, H.2.2⟩⟩

/-! ## conjugation -/

def cV (v : Vc M N) : Vc M N := (cj v.2.1, cj v.1, cj v.2.2)
def cD (d : Dc M h) : Dc M h := (cj d.2.1, cj d.1, cj d.2.2)

theorem cj_cj {X : Type} (f : X → ℂ) : cj (cj f) = f := by funext x; simp [cj]

theorem real_iff (v : Vc M N) : (toF v).Real ↔ cV v = v := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : v.2.1 = cj v.1 := funext h1
    have e2 : cj v.2.2 = v.2.2 := funext fun b => Complex.conj_eq_iff_im.2 (h2 b)
    show (cj v.2.1, cj v.1, cj v.2.2) = v
    rw [e2, ← e1, e1, cj_cj]
    exact Prod.ext rfl (Prod.ext e1.symm rfl)
  · intro H
    have e1 : cj v.1 = v.2.1 := congrArg (fun v => v.2.1) H
    have e2 : cj v.2.2 = v.2.2 := congrArg (fun v => v.2.2) H
    exact ⟨fun x => (congrFun e1 x).symm, fun b => Complex.conj_eq_iff_im.1 (congrFun e2 b)⟩

theorem dreal_cD {ζ ζ' : Sc M h} {a : Bf M h} (H : DReal ζ ζ' a) : cD (ζ, ζ', a) = (ζ, ζ', a) := by
  have e1 : ζ' = cj ζ := funext H.1
  have e2 : cj a = a := funext fun b => Complex.conj_eq_iff_im.2 (H.2 b)
  show (cj ζ', cj ζ, cj a) = _
  rw [e2, ← e1, e1, cj_cj]

theorem cj_cont {X : Type} : Continuous (cj : (X → ℂ) → (X → ℂ)) := continuous_pi fun x => Complex.continuous_conj.comp (continuous_apply x)
theorem cV_cont : Continuous (cV : Vc M N → Vc M N) :=
  (cj_cont.comp (continuous_fst.comp continuous_snd)).prodMk ((cj_cont.comp continuous_fst).prodMk (cj_cont.comp (continuous_snd.comp continuous_snd)))
theorem real_closed : IsClosed {v : Vc M N | cV v = v} := isClosed_eq cV_cont continuous_id
theorem cV_add (v w : Vc M N) : cV (v + w) = cV v + cV w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [cV, cj]

/-! ## the fixed point form of the critical equations -/

/-- the map whose fixed points are the critical configurations: a linear part in the data and a quadratically small part. -/
structure TM [LamR] (K : GKer M N δ Mc) (h : ℕ) (x₀ g Cl Cn : ℝ) where
  L : Dc M h → Vc M N
  Φ : Vc M N × Dc M h → Vc M N
  crit : ∀ v d, Crit K h x₀ (toF v) d.1 d.2.1 d.2.2 ↔ L d + Φ (v, d) = v
  L_sub : ∀ d d', L d - L d' = L (d - d')
  L_bd : ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (d : s.Om → Dc M h) (e : ℝ), 0 ≤ e → (nD M N h).N s d e → (nV M N h).N s (fun ω => L (d ω)) (Cl * e)
  Φ_bd : ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (X : s.Om → Vc M N × Dc M h) (c : ℝ), x₀ * 5 ^ (N - h) ≤ c → 0 < c → c ≤ 1 / 1000 → (nX M N h).N s X c → (nV M N h).N s (fun ω => Φ (X ω)) (Cn * c ^ 2)
  L_cj : ∀ d, cV (L d) = L (cD d)
  Φ_cj : ∀ v d, cV (Φ (v, d)) = Φ (cV v, cD d)
  Φ_zero : Φ (0, 0) = 0
  L_diff : Differentiable ℂ L
  Φ_diff : Differentiable ℂ Φ

/-- the constants. -/
def Clin (δ Mc C : ℝ) : ℝ := 4 + 2 * C + cK δ Mc
def Cnl [LamR] (δ Mc C : ℝ) : ℝ := 12000 * lamHi * C + 2000000 * cK δ Mc ^ 3

theorem tm_top [LamR] (hg : 0 ≤ g) (hg1 : g ≤ 1) (K : GKer M N δ Mc) (x₀ : ℝ) {C : ℝ} (hC : 0 ≤ C) (hMc : 0 ≤ Mc) : Nonempty (TM K N x₀ g (Clin δ Mc C) (Cnl δ Mc C)) := by
  have hc := cK_nonneg (δ := δ) hMc
  have hl : lu N N = 1 := by simp [lu]
  refine ⟨{ L := fun d => (fun x => d.1 (prj N N x), fun x => d.2.1 (prj N N x), fun b => d.2.2 (prj N N b.1, b.2)), Φ := fun _ => 0, crit := ?_, L_sub := fun _ _ => rfl, L_bd := ?_, Φ_bd := ?_, L_cj := fun _ => rfl, Φ_cj := fun _ _ => ?_, Φ_zero := rfl, L_diff := by fun_prop, Φ_diff := by fun_prop }⟩
  · intro v d
    rw [add_zero]
    constructor
    · intro H
      refine Prod.ext (funext fun x => (H.top rfl x).1) (Prod.ext (funext fun x => (H.top rfl x).2) (funext fun b => ?_))
      have := H.avg
      rw [Qb_self] at this
      show d.2.2 (prj N N b.1, b.2) = v.2.2 b
      rw [prj_self, ← this]; rfl
    · intro H
      have e3 : v.2.2 = d.2.2 := by
        have : _ = v.2.2 := congrArg (fun v => v.2.2) H
        rw [← this]; funext b; show d.2.2 (prj N N b.1, b.2) = _; rw [prj_self]
      refine ⟨by rw [Qb_self]; exact e3, fun _ x => ⟨congrFun (congrArg (fun v => v.1) H) x, congrFun (congrArg (fun v => v.2.1) H) x⟩, fun h => absurd h (lt_irrefl _), fun b => ?_⟩
      rw [HH_top]
      unfold GKer.DD
      rw [Finset.Ioc_self, Finset.sum_empty, sub_zero]
      exact congrFun e3 b
  · intro s hs d e he hd
    obtain ⟨h1, h2, h3⟩ := nD_iff.1 hd
    rw [hl, mul_one] at h3
    have hCl : 4 * e ≤ Clin δ Mc C * e := mul_le_mul_of_nonneg_right (by unfold Clin; linarith) he
    have key : ∀ ζ : s.Om → Sc M N, Zb N N s ζ e → Sb N N s (fun ω x => ζ ω (prj N N x)) (Clin δ Mc C * e) := fun ζ hζ =>
      ⟨fun x => (hζ x).mono (by rw [hl]; linarith), fun x ν => ((mv1 hs hg hg1 (dT_ev1 x ν) (hζ (x + ev _ ν))).sub (hζ x)).mono (by rw [hl]; linarith)⟩
    refine nV_iff.2 ⟨key _ h1, key _ h2, fun b => (h3 b.1 b.2).mono (by rw [hl]; linarith), fun b ν => ((mv1 hs hg hg1 (dT_ev1 b.1 ν) (h3 (b.1 + ev _ ν) b.2)).sub (h3 b.1 b.2)).mono (by rw [hl]; linarith)⟩
  · intro s hs X c _ hc0 _ _ j
    have h1 := Sys.NB.const (s := s) ((nV M N N).pos j) (0 : ℂ)
    refine (h1.congr fun ω => by rw [map_zero]).mono ?_
    rw [norm_zero]
    have := (nV_scl (h := N) j).1
    have := lamHi_pos; unfold Cnl; positivity
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [cV, cj]

theorem tm_low [LamR] (hh : h < N) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hgδ : g ≤ δ / 2) (hδ : 0 < δ) (K : GKer M N δ Mc) {x₀ : ℝ} (hx0 : 0 ≤ x₀) {C : ℝ} (hC : 0 ≤ C) (hMc : 0 ≤ Mc) (S : SG M N h g C) :
    Nonempty (TM K h x₀ g (Clin δ Mc C) (Cnl δ Mc C)) := by
  have hc := cK_nonneg (δ := δ) hMc
  have h0 := lu_pos (N := N) (h := h)
  have hp := pc_bd hh
  have hL2 : (25 : ℝ) ^ (N - h) * lu N h ^ 3 = lu N h := by rw [lu25]; calc _ = (lu N h * 5 ^ (N - h)) ^ 2 * lu N h := by ring
                                                              _ = _ := by rw [lu_mul]; ring
  have hL1 : (5 : ℝ) ^ (N - h) * lu N h ^ 3 = lu N h ^ 2 := by calc _ = (lu N h * 5 ^ (N - h)) * lu N h ^ 2 := by ring
                                                              _ = _ := by rw [lu_mul]; ring
  have sg : ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (f : s.Om → Si (side M N) → ℂ) (B C' : ℝ), 0 ≤ B → C * B ≤ C' → (∀ x, s.NB x (fun ω => f ω x) (B * lu N h ^ 3)) → Sb N h s (fun ω x => ∑ x', (S.G x x' : ℂ) * f ω x') C' := by
    intro s hs f B C' hB hC' hf
    have H := fun x => SG_NB hs hg hg1 hgδ hδ hMc S (by positivity) hf x
    refine ⟨fun x => (H x).1.mono ?_, fun x ν => ((H x).2 ν).mono ?_⟩
    · calc C * 25 ^ (N - h) * (B * lu N h ^ 3) = C * B * (25 ^ (N - h) * lu N h ^ 3) := by ring
        _ ≤ _ := by rw [hL2]; exact mul_le_mul_of_nonneg_right hC' h0.le
    · calc C * 5 ^ (N - h) * (B * lu N h ^ 3) = C * B * (5 ^ (N - h) * lu N h ^ 3) := by ring
        _ ≤ _ := by rw [hL1]; exact mul_le_mul_of_nonneg_right hC' (by positivity)
  have gcj : ∀ (f : Si (side M N) → ℂ) x, (starRingEnd ℂ) (∑ x', (S.G x x' : ℂ) * f x') = ∑ x', (S.G x x' : ℂ) * (starRingEnd ℂ) (f x') := fun f x => by simp [map_sum]
  refine ⟨{ L := fun d => (fun x => ∑ x', (S.G x x' : ℂ) * ((pc N h : ℂ) * d.1 (prj N h x')), fun x => ∑ x', (S.G x x' : ℂ) * ((pc N h : ℂ) * d.2.1 (prj N h x')), fun b => K.HH h d.2.2 b),
            Φ := fun X => (fun x => ∑ x', (S.G x x' : ℂ) * R1 h x₀ X.1.2.2 X.1.1 X.1.2.1 X.2.1 x', fun x => ∑ x', (S.G x x' : ℂ) * R1 h x₀ (-X.1.2.2) X.1.2.1 X.1.1 X.2.2.1 x',
              fun b => -K.DD h (curJ h (toF X.1) X.2.1 X.2.2.1) b),
            crit := ?_, L_sub := ?_, L_bd := ?_, Φ_bd := ?_, L_cj := ?_, Φ_cj := ?_, Φ_zero := ?_, L_diff := ?_, Φ_diff := ?_ }⟩
  · intro v d
    -- one scalar equation as a fixed point equation
    have key : ∀ (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h), (∀ x, eqS h x₀ α ψ ψ' ζ x = 0) ↔
        (fun x => ∑ x', (S.G x x' : ℂ) * ((pc N h : ℂ) * ζ (prj N h x')) + ∑ x', (S.G x x' : ℂ) * R1 h x₀ α ψ ψ' ζ x') = ψ := by
      intro α ψ ψ' ζ
      have e1 : (fun x => ∑ x', (S.G x x' : ℂ) * ((pc N h : ℂ) * ζ (prj N h x')) + ∑ x', (S.G x x' : ℂ) * R1 h x₀ α ψ ψ' ζ x') = fun x => ∑ x', (S.G x x' : ℂ) * (A0 M N h ψ x' - eqS h x₀ α ψ ψ' ζ x') := by
        funext x
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x' _ => ?_
        unfold R1; ring
      rw [e1]
      constructor
      · intro H; funext x
        simp only [H, sub_zero]
        exact S.left ψ x
      · intro H x
        have h1 := S.right (fun x' => A0 M N h ψ x' - eqS h x₀ α ψ ψ' ζ x') x
        rw [H] at h1
        exact (sub_eq_self.1 h1.symm)
    constructor
    · intro H
      refine Prod.ext ((key _ _ _ _).1 fun x => (H.sca hh x).1) (Prod.ext ((key _ _ _ _).1 fun x => (H.sca hh x).2) (funext fun b => ?_))
      exact (sub_eq_add_neg _ _).symm.trans (H.lnd b).symm
    · intro H
      have e1 := (key _ _ _ _).2 (congrArg (fun v => v.1) H)
      have e2 := (key _ _ _ _).2 (congrArg (fun v => v.2.1) H)
      have e3 : ∀ b, v.2.2 b = K.HH h d.2.2 b - K.DD h (curJ h (toF v) d.1 d.2.1) b := fun b => (congrFun (congrArg (fun v => v.2.2) H) b).symm.trans (sub_eq_add_neg _ _).symm
      refine ⟨?_, fun h => absurd h hh.ne, fun _ x => ⟨e1 x, e2 x⟩, e3⟩
      have : (toF v).α = fun b => K.HH h d.2.2 b - K.DD h (curJ h (toF v) d.1 d.2.1) b := funext e3
      rw [this]; exact Qb_crit K hh.le _ _
  · intro d d'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x; simp only [Prod.fst_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    · funext x; simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    · funext b; simp only [GKer.HH, Prod.snd_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  · intro s hs d e he hd
    obtain ⟨h1, h2, h3⟩ := nD_iff.1 hd
    have key : ∀ ζ : s.Om → Sc M h, Zb N h s ζ e → ∀ x, s.NB x (fun ω => (pc N h : ℂ) * ζ ω (prj N h x)) (2 * e * lu N h ^ 3) := fun ζ hζ x => by
      refine ((hζ x).const_mul _).mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      have := mul_le_mul_of_nonneg_right hp.2 (show 0 ≤ e * lu N h by positivity)
      linarith
    have hCl : C * (2 * e) ≤ Clin δ Mc C * e := by unfold Clin; nlinarith [mul_nonneg hc he]
    have hCl2 : cK δ Mc * e ≤ Clin δ Mc C * e := by unfold Clin; nlinarith [mul_nonneg hC he]
    refine nV_iff.2 ⟨sg s hs _ (2 * e) _ (by positivity) hCl (key _ h1), sg s hs _ (2 * e) _ (by positivity) hCl (key _ h2), fun b => ?_, fun b ν => ?_⟩
    · refine (HH_NB hs hg hg1 hgδ hδ hMc K le_rfl hh.le (by positivity) h3 b).mono ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCl2 h0.le
    · refine (dHH_NB hs hg hg1 hgδ hδ hMc K le_rfl hh.le (by positivity) h3 b ν).mono ?_
      calc _ = cK δ Mc * e * lu N h ^ 2 := by unfold lu; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCl2 (by positivity)
  · intro s hs X c hx hc0 hc1 hX
    obtain ⟨hv, hd⟩ := nX_iff.1 hX
    obtain ⟨v1, v2, v3⟩ := nV_iff.1 hv
    obtain ⟨d1, d2, d3⟩ := nD_iff.1 hd
    have hx' : x₀ ≤ c * lu N h := by
      have : x₀ = x₀ * 5 ^ (N - h) * lu N h := by rw [mul_assoc, mul_comm (5 ^ (N - h)) (lu N h), lu_mul, mul_one]
      rw [this]; exact mul_le_mul_of_nonneg_right hx h0.le
    have hc1' : 1000 * c ≤ 1 := by linarith
    have hCn : C * (12000 * (lamHi * c ^ 2)) ≤ Cnl δ Mc C * c ^ 2 := by
      unfold Cnl
      have : 0 ≤ cK δ Mc ^ 3 * c ^ 2 := by positivity
      linarith
    have hCn2 : cK δ Mc ^ 3 * (2000000 * c ^ 2) ≤ Cnl δ Mc C * c ^ 2 := by
      unfold Cnl
      have : 0 ≤ lamHi * (C * c ^ 2) := mul_nonneg lamHi_pos.le (by positivity)
      linarith
    have hJ := curJ_NB hs hg hg1 hh (F := fun ω => toF (X ω).1) hc0.le hc1' v3 v1 v2 d1 d2
    refine nV_iff.2 ⟨sg s hs _ (12000 * (lamHi * c ^ 2)) _ (mul_nonneg (by norm_num) (mul_nonneg lamHi_pos.le (sq_nonneg c))) hCn (R1_NB hs hg hg1 hh hc0.le hc1' hx0 hx' v3 v1 v2 d1),
      sg s hs _ (12000 * (lamHi * c ^ 2)) _ (mul_nonneg (by norm_num) (mul_nonneg lamHi_pos.le (sq_nonneg c))) hCn (R1_NB hs hg hg1 hh hc0.le hc1' hx0 hx' v3.neg v2 v1 d2), fun b => ?_, fun b ν => ?_⟩
    · refine (DD_NB hs hg hg1 hgδ hδ hMc K (by positivity) hJ b).neg.mono ?_
      calc _ = cK δ Mc ^ 3 * (2000000 * c ^ 2) * (25 ^ (N - h) * lu N h ^ 3) := by ring
        _ ≤ _ := by rw [hL2]; exact mul_le_mul_of_nonneg_right hCn2 h0.le
    · refine ((dDD_NB hs hg hg1 hgδ hδ hMc K (by positivity) hJ b ν).neg.congr fun ω => by ring).mono ?_
      calc _ = cK δ Mc ^ 3 * (2000000 * c ^ 2) * (5 ^ (N - h) * lu N h ^ 3) := by ring
        _ ≤ _ := by rw [hL1]; exact mul_le_mul_of_nonneg_right hCn2 (by positivity)
  · intro d
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x; simp only [cV, cD, cj_apply, gcj, map_mul, Complex.conj_ofReal]
    · funext x; simp only [cV, cD, cj_apply, gcj, map_mul, Complex.conj_ofReal]
    · funext b; exact HH_cj K h _ b
  · intro v d
    have e1 : cj (-v.2.2) = -cj v.2.2 := by funext b; simp [cj_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x; simp only [cV, cD, cj_apply, gcj, R1_cj, e1, neg_neg]
    · funext x; simp only [cV, cD, cj_apply, gcj, R1_cj]
    · funext b
      show (starRingEnd ℂ) (-K.DD h (curJ h (toF v) d.1 d.2.1) b) = _
      rw [map_neg, DD_cj]
      have : cj (curJ h (toF v) d.1 d.2.1) = curJ h (toF (cV v)) (cD d).1 (cD d).2.1 := funext fun e => curJ_cj _ _ _ e
      rw [this]
  · have r0 : ∀ x, R1 h x₀ (0 : Bf M N) (0 : Sc M N) (0 : Sc M N) (0 : Sc M h) x = 0 := fun x => by
      unfold R1 eqS lapA mea
      rw [map_zero]; simp
    have r1 : curJ h (toF (0 : Vc M N)) (0 : Sc M h) (0 : Sc M h) = 0 := by
      funext e; unfold curJ mea toF; simp
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      show ∑ x', (S.G x x' : ℂ) * R1 h x₀ (0 : Bf M N) (0 : Sc M N) (0 : Sc M N) (0 : Sc M h) x' = 0
      simp [r0]
    · funext x
      show ∑ x', (S.G x x' : ℂ) * R1 h x₀ (-(0 : Bf M N)) (0 : Sc M N) (0 : Sc M N) (0 : Sc M h) x' = 0
      rw [neg_zero]; simp [r0]
    · funext b
      show -K.DD h (curJ h (toF (0 : Vc M N)) (0 : Sc M h) (0 : Sc M h)) b = 0
      rw [r1]; unfold GKer.DD GKer.HH; simp
  · unfold GKer.HH; fun_prop
  · have a1 : Differentiable ℂ fun X : Vc M N × Dc M h => X.1.2.2 := by fun_prop
    have a2 : Differentiable ℂ fun X : Vc M N × Dc M h => X.1.1 := by fun_prop
    have a3 : Differentiable ℂ fun X : Vc M N × Dc M h => X.1.2.1 := by fun_prop
    have a4 : Differentiable ℂ fun X : Vc M N × Dc M h => X.2.1 := by fun_prop
    have a5 : Differentiable ℂ fun X : Vc M N × Dc M h => X.2.2.1 := by fun_prop
    refine Differentiable.prodMk (differentiable_pi.2 fun x => ?_) (Differentiable.prodMk (differentiable_pi.2 fun x => ?_) (differentiable_pi.2 fun b => ?_))
    · exact Differentiable.fun_sum fun x' _ => (R1_diff x₀ a1 a2 a3 a4 x').const_mul _
    · exact Differentiable.fun_sum fun x' _ => (R1_diff x₀ a1.neg a3 a2 a5 x').const_mul _
    · exact (DD_diff K (fun e => curJ_diff a1 a2 a3 a4 a5 e) b).neg

end

end MiP
end PaperLean

end

/-! # Part I: the bound of the data, covariant and ordinary differences -/

section

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc : ℝ}

/-! ## sums over the faces of a block: the mean of a divergence -/

theorem sum_offs {E : Type*} [AddCommMonoid E] (μ : Fin 3) (f : Offs → E) : ∑ t, f t = ∑ t ∈ univ.filter (fun t : Offs => t μ = 0), ∑ j : Fin 5, f (Function.update t μ j) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun t => (Function.update t μ 0, t μ)) (fun p => Function.update p.1 μ p.2) (fun t _ => ?_) (fun _ _ => Finset.mem_univ _) (fun t _ => ?_) (fun p hp => ?_) (fun t _ => ?_)
  · simp
  · simp
  · obtain ⟨t, j⟩ := p
    have h1 : t μ = 0 := by simpa using hp
    refine Prod.ext ?_ (by simp)
    simp only [Function.update_idem]
    rw [← h1, Function.update_eq_self]
  · simp

theorem card_face (μ : Fin 3) : (univ.filter (fun t : Offs => t μ = 0)).card = 25 := by
  have h := sum_offs μ fun _ => (1 : ℕ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Fintype.card_pi, Finset.prod_const] at h
  omega

/-- the sum of a function over the fine sites in the lower face, in the direction `μ`, of the block of a site. -/
def fsum (N : ℕ) (μ : Fin 3) (u : Sc M N) (i : ℕ) : Sc M i :=
  desc (F := fun i => Sc M i) (fun i U y => ∑ t ∈ univ.filter (fun t : Offs => t μ = 0), U (pts i y t)) N (emb N u) i

theorem fsum_lt (μ : Fin 3) (u : Sc M N) {i : ℕ} (hi : i < N) (y : Si (side M i)) : fsum N μ u i y = ∑ t ∈ univ.filter (fun t : Offs => t μ = 0), fsum N μ u (i + 1) (pts i y t) :=
  congrFun (desc_lt (F := fun i => Sc M i) _ N _ hi) y
theorem fsum_top (μ : Fin 3) (u : Sc M N) : fsum N μ u N = u := by
  unfold fsum; rw [desc_ge _ _ _ (lt_irrefl N)]; exact emb_self (F := fun i => Sc M i) N u

theorem pts_step (i : ℕ) (y : Si (side M i)) (t : Offs) (μ : Fin 3) (ht : t μ = 0) (j : Fin 5) : pts i y (Function.update t μ j) = pts i y t + (j : ℕ) • ev _ μ := by
  have hj : (t μ : ℕ) + (j : ℕ) < 5 := by rw [ht]; simp
  have := AvP.pt_step (n := side M i) y t μ j hj
  refine Eq.trans ?_ this.symm
  show pt (n := side M i) y _ = _
  congr 2
  apply Fin.ext; simp [ht]

theorem pts_shift (i : ℕ) (y : Si (side M i)) (t : Offs) (μ : Fin 3) : pts i (y + ev _ μ) t = pts i y t + 5 • ev _ μ := AvP.pt_shift (n := side M i) y t μ

theorem tele (μ : Fin 3) (u : Sc M N) {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) : ∑ x ∈ fib N i y, (u (x + ev _ μ) - u x) = fsum N μ u i (y + ev _ μ) - fsum N μ u i y := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [fib_self, fsum_top, Finset.sum_singleton]
  | succ k ih =>
    have hiN : i < N := by omega
    rw [sum_fib hiN, fsum_lt μ u hiN, fsum_lt μ u hiN, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun t _ => ih (i := i + 1) (by omega) (pts i y t) (by omega), sum_offs μ]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h0 : t μ = 0 := by simpa using ht
    have h2 : ∀ j : Fin 5, fsum N μ u (i + 1) (pts i y (Function.update t μ j) + ev _ μ) - fsum N μ u (i + 1) (pts i y (Function.update t μ j)) =
        (fun j : ℕ => fsum N μ u (i + 1) (pts i y t + (j + 1) • ev _ μ) - fsum N μ u (i + 1) (pts i y t + j • ev _ μ)) (j : ℕ) := fun j => by
      show _ = fsum N μ u (i + 1) (pts i y t + ((j : ℕ) + 1) • ev _ μ) - fsum N μ u (i + 1) (pts i y t + (j : ℕ) • ev _ μ)
      rw [pts_step i y t μ h0, add_smul, one_smul, add_assoc]
    rw [Finset.sum_congr rfl fun j _ => h2 j, Fin.sum_univ_eq_sum_range (fun j : ℕ => fsum N μ u (i + 1) (pts i y t + (j + 1) • ev _ μ) - fsum N μ u (i + 1) (pts i y t + j • ev _ μ)) 5,
      Finset.sum_range_sub (fun j => fsum N μ u (i + 1) (pts i y t + j • ev _ μ)) 5, pts_shift, zero_smul, add_zero]

theorem fsum_NB (μ : Fin 3) {u : s.Om → Sc M N} {x₀ : Si (side M N)} {B : ℝ} {i : ℕ} (hi : i ≤ N) (y : Si (side M i)) (hu : ∀ x ∈ fib N i y, s.NB x₀ (fun ω => u ω x) B) :
    s.NB x₀ (fun ω => fsum N μ (u ω) i y) (25 ^ (N - i) * B) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    simp only [fsum_top, pow_zero, one_mul]
    exact hu y (by rw [fib_self]; exact Finset.mem_singleton_self _)
  | succ k ih =>
    have hiN : i < N := by omega
    simp only [fsum_lt μ _ hiN]
    refine (Sys.NB.sum _ (B := fun _ => 25 ^ k * B) fun t _ => ih (i := i + 1) (by omega) (pts i y t) (fun x hx => hu x ?_) (by omega)).mono (le_of_eq ?_)
    · rw [mem_fib] at hx ⊢; rw [prj_lt hiN, hx, bls_pts]
    · rw [Finset.sum_const, card_face, nsmul_eq_mul, pow_succ]; push_cast; ring

/-! ## the bound of the data of a critical configuration -/

section
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1)
include hs hg hg1

/-- the block mean of the free Laplacian is smaller than the Laplacian by one power of the block. -/
theorem lapmean_NB (hhN : h ≤ N) {ψ : s.Om → Sc M N} {c : ℝ} (hc : 0 ≤ c) (hψ : Sb N h s ψ c) (x₀ : Si (side M N)) :
    s.NB x₀ (fun ω => (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h (prj N h x₀), lapA 0 (ψ ω) x) (108 * c * lu N h ^ 3) := by
  have h0 := lu_pos (N := N) (h := h)
  set y := prj N h x₀ with hy
  let u : Fin 3 → s.Om → Sc M N := fun ν ω x => ψ ω x - ψ ω (x - ev _ ν)
  have hu : ∀ ν x, s.NB x (fun ω => u ν ω x) (3 * (c * lu N h ^ 2)) := fun ν x => (mv1 hs hg hg1 (dT_ev1' x ν) (hψ.d (x - ev _ ν) ν)).congr fun ω => by simp only [u, sub_add_cancel]
  have k1 : ∀ ν, s.NB x₀ (fun ω => fsum N ν (u ν ω) h y) (25 ^ (N - h) * (9 * (c * lu N h ^ 2))) := fun ν => fsum_NB ν hhN y fun x hx =>
    (mvb hs hg hg1 hhN (mem_fib.1 hx) (hu ν x)).mono (le_of_eq (by ring))
  have k2 : ∀ ν, s.NB x₀ (fun ω => fsum N ν (u ν ω) h (y + ev _ ν)) (25 ^ (N - h) * (27 * (c * lu N h ^ 2))) := fun ν => fsum_NB ν hhN _ fun x hx => by
    refine (mv hs hg hg1 2 ?_ (hu ν x)).mono (le_of_eq (by ring))
    have h1 := dT_prj hhN x₀ x
    rw [mem_fib.1 hx, ← hy] at h1
    have h2 := dT_ev1 y ν
    have h3 : 5 ^ (N - h) * (dT y (y + ev _ ν) + 1) ≤ 5 ^ (N - h) * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have k3 := ((Sys.NB.sum univ (B := fun _ => 25 ^ (N - h) * (27 * (c * lu N h ^ 2)) + 25 ^ (N - h) * (9 * (c * lu N h ^ 2))) fun ν _ => (k2 ν).sub (k1 ν)).neg).const_mul ((1 / 125 : ℂ) ^ (N - h))
  refine (k3.congr fun ω => ?_).mono (le_of_eq ?_)
  · congr 1
    rw [← Finset.sum_neg_distrib]
    unfold lapA
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← tele ν (u ν ω) hhN y, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [u, add_sub_cancel_right, Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul]; ring
  · rw [norm_pow]
    have e1 : ‖(1 / 125 : ℂ)‖ = 1 / 125 := by norm_num
    have e2 : (1 / 125 : ℝ) ^ (N - h) * 25 ^ (N - h) = lu N h := by unfold lu; rw [← mul_pow]; norm_num
    rw [e1]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ = 108 * c * lu N h ^ 2 * ((1 / 125 : ℝ) ^ (N - h) * 25 ^ (N - h)) := by push_cast; ring
      _ = _ := by rw [e2]; ring

theorem zeta_NB [LamR] (hhN : h < N) {x₀ : ℝ} {α : s.Om → Bf M N} {ψ ψ' : s.Om → Sc M N} {ζ : s.Om → Sc M h} {c : ℝ} (hc : 0 ≤ c) (hcL : 10000 * (lamHi * c) ≤ 1) (hx0 : 0 ≤ x₀) (hx : x₀ ≤ c * lu N h)
    (hα : Ab N h s α c) (hψ : Sb N h s ψ c) (hψ' : Sb N h s ψ' c) (hE : ∀ ω x, eqS h x₀ (α ω) (ψ ω) (ψ' ω) (ζ ω) x = 0) : Zb N h s ζ (300 * c) := by
  intro z
  have h0 := lu_pos (N := N) (h := h)
  have hp := pc_bd hhN
  have hc1 : 10000 * c ≤ 1 := by have := le_mul_of_one_le_left hc one_le_lamHi; linarith
  have hc1' : 1000 * c ≤ 1 := by linarith
  have hk : ∀ t : ℝ, 0 ≤ t → t ≤ lamHi * t := fun t ht => le_mul_of_one_le_left ht one_le_lamHi
  set y := prj N h z with hy
  -- the mean of the phases
  have r1 : s.NB z (fun ω => (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, -(Complex.exp (-Complex.I * th N h (α ω) x) - 1)) (1296 * c) := by
    refine mean_NB hhN.le y (f := fun x ω => -(Complex.exp (-Complex.I * th N h (α ω) x) - 1)) fun x hx => ?_
    exact ((expm (nimul (mvb hs hg hg1 hhN.le (mem_fib.1 hx) (th_Ab hs hg hg1 hc hα x))) (by linarith)).neg).mono (le_of_eq (by ring))
  -- the mean of the kinetic term and of the potential
  have r2 := lapmean_NB hs hg hg1 hhN.le hc hψ z
  have r3 : s.NB z (fun ω => (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, (-(lapA 0 (ψ ω) x - lapA (α ω) (ψ ω) x) + 4 * lamR * (ψ' ω x * ψ ω x - (x₀ : ℂ) ^ 2) * ψ ω x)) (570 * (lamHi * c ^ 2) * lu N h ^ 3) := by
    refine mean_NB hhN.le y (f := fun x ω => -(lapA 0 (ψ ω) x - lapA (α ω) (ψ ω) x) + 4 * lamR * (ψ' ω x * ψ ω x - (x₀ : ℂ) ^ 2) * ψ ω x) fun x hx' => ?_
    refine (mvb hs hg hg1 hhN.le (mem_fib.1 hx') ((lapdiff_NB hs hg hg1 hc hc1' hα hψ x).neg.add (cub_NB hs hg hg1 hc hc1' hx0 hx x (hψ.f x) (hψ'.f x)))).mono (by have := hk (c ^ 2 * lu N h ^ 3) (by positivity); linarith)
  have r4 := mea_NB hs hg hg1 hhN.le hc hc1' hα hψ.f z
  have hr : 1296 * c < 1 := by linarith
  have hpc : 0 < pc N h := by have : 0 < lu N h ^ 2 := by positivity
                              linarith [hp.1]
  refine ((r4.add ((((r2.add r3).mul (r1.inv hr))).const_mul ((pc N h : ℂ)⁻¹))).congr fun ω => ?_).mono ?_
  · have hne := r1.one_sub_ne_zero hr ω
    have hpc' : (pc N h : ℂ) ≠ 0 := by exact_mod_cast hpc.ne'
    have e1 : (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, (1 : ℂ) = 1 := by
      rw [Finset.sum_const, card_fib hhN.le, nsmul_eq_mul]; push_cast; rw [mul_one, ← mul_pow]; norm_num
    have e2 : 1 - (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, -(Complex.exp (-Complex.I * th N h (α ω) x) - 1) = (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, Complex.exp (-Complex.I * th N h (α ω) x) := by
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib]; linear_combination -e1
    have e3 : (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, lapA 0 (ψ ω) x + (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, (-(lapA 0 (ψ ω) x - lapA (α ω) (ψ ω) x) + 4 * lamR * (ψ' ω x * ψ ω x - (x₀ : ℂ) ^ 2) * ψ ω x) =
        (pc N h : ℂ) * ((1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, Complex.exp (-Complex.I * th N h (α ω) x)) * (ζ ω y - mea N h (α ω) (ψ ω) y) := by
      rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h1 := hE ω x
      have e3 : ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) = (pc N h : ℂ) := rfl
      unfold eqS at h1
      rw [mem_fib.1 hx, e3] at h1
      linear_combination (1 / 125 : ℂ) ^ (N - h) * h1
    rw [e2] at hne
    rw [e3, e2]
    generalize (1 / 125 : ℂ) ^ (N - h) * ∑ x ∈ fib N h y, Complex.exp (-Complex.I * th N h (α ω) x) = m at hne ⊢
    show ζ ω y = mea N h (α ω) (ψ ω) y + (pc N h : ℂ)⁻¹ * ((pc N h : ℂ) * m * (ζ ω y - mea N h (α ω) (ψ ω) y) * m⁻¹)
    field_simp
    ring
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpc]
    have h1 : (1 - 1296 * c)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : (pc N h)⁻¹ ≤ (lu N h ^ 2)⁻¹ := inv_anti₀ (by positivity) hp.1
    have h3 : 570 * (lamHi * c ^ 2) * lu N h ^ 3 ≤ c * lu N h ^ 3 := by
      have e1 : 0 ≤ c * lu N h ^ 3 := by positivity
      have e2 : 10000 * (lamHi * c) * (c * lu N h ^ 3) ≤ 1 * (c * lu N h ^ 3) := mul_le_mul_of_nonneg_right hcL e1
      have e3 : 0 ≤ lamHi * c * (c * lu N h ^ 3) := mul_nonneg (mul_nonneg lamHi_pos.le hc) e1
      linarith
    have h4 : (pc N h)⁻¹ * ((108 * c * lu N h ^ 3 + 570 * (lamHi * c ^ 2) * lu N h ^ 3) * (1 - 1296 * c)⁻¹) ≤ (lu N h ^ 2)⁻¹ * ((109 * c * lu N h ^ 3) * 2) := by
      have h5 : 0 ≤ (1 - 1296 * c)⁻¹ := inv_nonneg.2 (by linarith)
      gcongr
      linarith
    have h5 : (lu N h ^ 2)⁻¹ * ((109 * c * lu N h ^ 3) * 2) = 218 * c * lu N h := by field_simp; ring
    have h6 : 0 ≤ c * lu N h := by positivity
    rw [h5] at h4
    linarith

theorem dat_NB [LamR] (hhN : h ≤ N) (K : GKer M N δ Mc) {x₀ : ℝ} {v : s.Om → Vc M N} {d : s.Om → Dc M h} {c : ℝ} (hc : 0 ≤ c) (hcL : 10000 * (lamHi * c) ≤ 1) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ c)
    (hv : (nV M N h).N s v c) (hE : ∀ ω, Crit K h x₀ (toF (v ω)) (d ω).1 (d ω).2.1 (d ω).2.2) : (nD M N h).N s d (300 * c) := by
  have h0 := lu_pos (N := N) (h := h)
  have hcl : 0 ≤ c * lu N h := by positivity
  obtain ⟨v1, v2, v3⟩ := nV_iff.1 hv
  have hx' : x₀ ≤ c * lu N h := by
    have : x₀ = x₀ * 5 ^ (N - h) * lu N h := by rw [mul_assoc, mul_comm (5 ^ (N - h)) (lu N h), lu_mul, mul_one]
    rw [this]; exact mul_le_mul_of_nonneg_right hx h0.le
  have ha : ∀ x μ, s.NB x (fun ω => (d ω).2.2 (prj N h x, μ)) (300 * c * lu N h) := fun x μ => by
    refine ((Qb_NB' hs hg hg1 le_rfl hhN v3.f x μ).congr fun ω => ?_).mono (by linarith)
    rw [← (hE ω).avg]; rfl
  rcases eq_or_lt_of_le hhN with rfl | hlt
  · exact nD_iff.2 ⟨fun x => ((v1.f x).congr fun ω => ((hE ω).top rfl x).1).mono (by linarith), fun x => ((v2.f x).congr fun ω => ((hE ω).top rfl x).2).mono (by linarith), ha⟩
  · exact nD_iff.2 ⟨zeta_NB hs hg hg1 hlt hc hcL hx0 hx' v3 v1 v2 fun ω x => ((hE ω).sca hlt x).1, zeta_NB hs hg hg1 hlt hc hcL hx0 hx' v3.neg v2 v1 fun ω x => ((hE ω).sca hlt x).2, ha⟩

end

/-! ## covariant and ordinary differences -/

theorem dif_eq {n : ℕ} (α : Bo n → ℂ) (ψ : Si n → ℂ) (b : Bo n) : dif α ψ b = (ψ (b.1 + ev n b.2) - ψ b.1) + (Complex.exp (Complex.I * α b) - 1) * ψ (b.1 + ev n b.2) := by
  unfold dif; ring

section
variable (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1)
include hs hg hg1

theorem fbd_of (hhN : h ≤ N) {v : s.Om → Vc M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hv : (nV M N h).N s v c) : FBd N h s (fun ω => toF (v ω)) (7 * c) := by
  have h0 := lu_pos (N := N) (h := h)
  have h01 := lu_le (N := N) (h := h)
  have hcl : 0 ≤ c * lu N h := by positivity
  have hcl2 : 0 ≤ c * lu N h ^ 2 := by positivity
  obtain ⟨v1, v2, v3⟩ := nV_iff.1 hv
  have key : ∀ (ψ : s.Om → Sc M N) (α : s.Om → Bf M N), Sb N h s ψ c → Ab N h s α c → ∀ b, s.NB b.1 (fun ω => dif (α ω) (ψ ω) b) (7 * c * lu N h ^ 2) := fun ψ α hψ hα b => by
    simp only [dif_eq]
    refine ((hψ.d b.1 b.2).add ((expm (imul (hα.f b)) (by nlinarith)).mul (mv1 hs hg hg1 (dT_ev1 b.1 b.2) (hψ.f _)))).mono ?_
    nlinarith
  refine ⟨fun x => (v1.f x).mono ?_, fun x => (v2.f x).mono ?_, fun b => (key _ _ v1 v3 b).mono (by rw [lu_sq]), fun b => (key _ _ v2 v3.neg b).mono (by rw [lu_sq]), fun b => (v3.f b).mono ?_, fun b ν => (v3.d b ν).mono ?_⟩
  · show _ ≤ 7 * c * lu N h; linarith
  · show _ ≤ 7 * c * lu N h; linarith
  · show _ ≤ 7 * c * lu N h; linarith
  · rw [lu_sq]; linarith

theorem of_fbd (hhN : h ≤ N) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hF : FBd N h s F c) : (nV M N h).N s (fun ω => ofF (F ω)) (7 * c) := by
  have h0 := lu_pos (N := N) (h := h)
  have h01 := lu_le (N := N) (h := h)
  have hcl : 0 ≤ c * lu N h := by positivity
  have hcl2 : 0 ≤ c * lu N h ^ 2 := by positivity
  have key : ∀ (ψ : s.Om → Sc M N) (α : s.Om → Bf M N), (∀ x, s.NB x (fun ω => ψ ω x) (c * lu N h)) → (∀ b, s.NB b.1 (fun ω => α ω b) (c * lu N h)) → (∀ b, s.NB b.1 (fun ω => dif (α ω) (ψ ω) b) (c * lu N h ^ 2)) →
      Sb N h s ψ (7 * c) := fun ψ α hψ hα hd => by
    refine ⟨fun x => (hψ x).mono (by linarith), fun x ν => ?_⟩
    refine (((hd (x, ν)).sub ((expm (imul (hα (x, ν))) (by nlinarith)).mul (mv1 hs hg hg1 (dT_ev1 x ν) (hψ _)))).congr fun ω => ?_).mono ?_
    · rw [dif_eq]; ring
    · nlinarith
  have d1 := fun b => (hF.dψ_le b).mono (le_of_eq (by rw [lu_sq] : c * (1 / 25 : ℝ) ^ (N - h) = c * lu N h ^ 2))
  have d2 := fun b => (hF.dψ'_le b).mono (le_of_eq (by rw [lu_sq] : c * (1 / 25 : ℝ) ^ (N - h) = c * lu N h ^ 2))
  refine nV_iff.2 ⟨key _ _ hF.ψ_le hF.α_le d1, key _ _ hF.ψ'_le (fun b => (hF.α_le b).neg) d2, fun b => (hF.α_le b).mono ?_, fun b ν => (hF.dα_le b ν).mono ?_⟩
  · show _ ≤ 7 * c * lu N h; have : c * (1 / 5 : ℝ) ^ (N - h) = c * lu N h := rfl
    linarith
  · rw [lu_sq]; linarith

/-- closeness in the ordinary differences gives closeness in the covariant differences. -/
theorem fcl_of (hhN : h ≤ N) {v v' : s.Om → Vc M N} {c d : ℝ} (hc : 0 ≤ c) (hc1 : 10 * c ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hv : (nV M N h).N s v c) (hv' : (nV M N h).N s v' c)
    (hD : (nV M N h).N s (fun ω => v' ω - v ω) d) : FCl N h s (fun ω => toF (v' ω)) (fun ω => toF (v ω)) (10 * d) := by
  have h0 := lu_pos (N := N) (h := h)
  have h01 := lu_le (N := N) (h := h)
  have hdl : 0 ≤ d * lu N h := by positivity
  have hdl2 : 0 ≤ d * lu N h ^ 2 := by positivity
  obtain ⟨v1, v2, v3⟩ := nV_iff.1 hv
  obtain ⟨w1, w2, w3⟩ := nV_iff.1 hv'
  obtain ⟨u1, u2, u3⟩ := nV_iff.1 hD
  have key : ∀ (ψ ψ' : s.Om → Sc M N) (α α' : s.Om → Bf M N), Sb N h s ψ' c → Ab N h s α c → Sb N h s (fun ω => ψ' ω - ψ ω) d → Ab N h s (fun ω => α' ω - α ω) d →
      ∀ b, s.NB b.1 (fun ω => dif (α' ω) (ψ' ω) b - dif (α ω) (ψ ω) b) (10 * d * lu N h ^ 2) := fun ψ ψ' α α' hψ' hα hu hβ b => by
    have m1 := mv1 hs hg hg1 (dT_ev1 b.1 b.2) (hψ'.f (b.1 + ev _ b.2))
    have m2 := mv1 hs hg hg1 (dT_ev1 b.1 b.2) (hu.f (b.1 + ev _ b.2))
    have e1 := expb (imul (hα.f b)) (by nlinarith)
    have e2 := expm (imul (hα.f b)) (by nlinarith)
    have e3 := expm (imul (hβ.f b)) (by nlinarith)
    refine (((hu.d b.1 b.2).add (((e1.mul e3).mul m1).add (e2.mul m2))).congr fun ω => ?_).mono ?_
    · rw [dif_eq, dif_eq]
      simp only [Pi.sub_apply]
      have : Complex.exp (Complex.I * α' ω b) = Complex.exp (Complex.I * α ω b) * Complex.exp (Complex.I * (α' ω b - α ω b)) := by rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    · have h3 : c * (d * lu N h ^ 2) * 10 ≤ d * lu N h ^ 2 := by nlinarith
      nlinarith
  refine ⟨fun x => (u1.f x).mono ?_, fun x => (u2.f x).mono ?_, fun b => (key _ _ _ _ w1 v3 u1 u3 b).mono (by rw [lu_sq]), fun b => (key _ _ (fun ω => -(v ω).2.2) (fun ω => -(v' ω).2.2) w2 v3.neg u2 ?_ b).mono (by rw [lu_sq]),
    fun b => (u3.f b).mono ?_, fun b ν => ((u3.d b ν).congr fun ω => ?_).mono ?_⟩
  · show _ ≤ 10 * d * lu N h; linarith
  · show _ ≤ 10 * d * lu N h; linarith
  · exact ⟨fun b => (u3.f b).neg.congr fun ω => by simp only [Pi.neg_apply, Pi.sub_apply, Prod.snd_sub]; ring, fun b ν => (u3.d b ν).neg.congr fun ω => by simp only [Pi.neg_apply, Pi.sub_apply, Prod.snd_sub]; ring⟩
  · show _ ≤ 10 * d * lu N h; linarith
  · simp only [toF, Pi.sub_apply, Prod.snd_sub]; ring
  · rw [lu_sq]; linarith

end

end

end MiP
end PaperLean

end

/-! # Part J: displacement, stability, holomorphic dependence -/

section

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc x₀ Cl Cn : ℝ} {K : GKer M N δ Mc}

/-! ## contraction, displacement, stability -/

theorem N_const_zero {Q V : Type} [AddCommGroup V] [Module ℂ V] {n : Nrm Q V} (hn : ∀ j, 0 ≤ n.scl j) {s : Sys Q} {v : s.Om → V} (hv : ∀ ω, v ω = 0) {c : ℝ} (hc : 0 ≤ c) : n.N s v c := fun j =>
  ((Sys.NB.const (s := s) (n.pos j) (0 : ℂ)).congr fun ω => by rw [hv ω, map_zero]).mono (by rw [norm_zero]; exact mul_nonneg hc (hn j))

section
variable [LamR]
variable (T : TM K h x₀ g Cl Cn) (hCl : 0 ≤ Cl) (hCn : 0 ≤ Cn) {c : ℝ} (hc0 : 0 < c) (hc1 : 2 * c ≤ 1 / 1000) (hc2 : 16 * Cn * c ≤ 1) (hx : x₀ * 5 ^ (N - h) ≤ c)
include T hCl hCn hc0 hc1 hc2 hx

theorem lipX (hs : SysH N h g s) {X Y : s.Om → Vc M N × Dc M h} {D : ℝ} (hD : 0 < D) (hX : (nX M N h).N s X c) (hY : (nX M N h).N s Y c) (hXY : (nX M N h).N s (fun ω => X ω - Y ω) D) :
    (nV M N h).N s (fun ω => T.Φ (X ω) - T.Φ (Y ω)) (D / 2) := by
  have h1 := lip (n := nX M N h) (m := nV M N h) (fun j => (nV_scl j).1) T.Φ (SysH N h g) hCn (fun s w hw H => ext_lip H)
    (fun s H F c' h1 h2 h3 h4 => T.Φ_bd s H F c' h1 h2 h3 h4) hs hx hc0 hc1 hD hX hY hXY
  exact h1.mono (fun j => (nV_scl j).1) (by nlinarith)

/-- displacement of the data. -/
theorem disp (hhN : h ≤ N) (hs : SysH N h g s) {v : s.Om → Vc M N} {d dd : s.Om → Dc M h} {a b σ : ℝ} (hv : (nV M N h).N s v a) (hvE : ∀ ω, T.L (d ω) + T.Φ (v ω, d ω) = v ω)
    (hd : (nD M N h).N s d b) (hdd : (nD M N h).N s dd σ) (hσ : 0 ≤ σ) (hab : a + 2 * ((Cl + 1) * σ) ≤ c) (hb : 0 ≤ b) (hbc : b + σ ≤ c) :
    ∃ v' : s.Om → Vc M N, (∀ ω, T.L (d ω + dd ω) + T.Φ (v' ω, d ω + dd ω) = v' ω) ∧ (nV M N h).N s (fun ω => v' ω - v ω) (2 * ((Cl + 1) * σ)) ∧
      ∀ ω, cV (v ω) = v ω → cD (d ω + dd ω) = d ω + dd ω → cV (v' ω) = v' ω := by
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  rcases eq_or_lt_of_le hσ with rfl | hσ'
  · have hz : ∀ ω, dd ω = 0 := fun ω => by
      obtain ⟨h1, h2, h3⟩ := nD_iff.1 hdd
      have key : ∀ {f : s.Om → ℂ} {q : Si (side M N)}, s.NB q f (0 * lu N h) → f ω = 0 := fun hf => by simpa using hf.norm_le ω
      refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) (funext fun e => ?_))
      · have := key (h1 (lft hhN y)); rwa [prj_lft] at this
      · have := key (h2 (lft hhN y)); rwa [prj_lft] at this
      · have := key (h3 (lft hhN e.1) e.2); rwa [prj_lft] at this
    exact ⟨v, fun ω => by rw [hz ω, add_zero]; exact hvE ω, N_const_zero hnV (fun ω => sub_self _) (by simp), fun ω h1 _ => h1⟩
  · have hdt : (nD M N h).N s (fun ω => d ω + dd ω) c := (hd.add hdd).mono nD_scl hbc
    have hdc : (nD M N h).N s d c := hd.mono nD_scl (by linarith)
    have hρ : 0 < (Cl + 1) * σ := by positivity
    have hvc : (nV M N h).N s v c := hv.mono hnV (by linarith)
    obtain ⟨F, h1, h2, h3⟩ := fixp (nV M N h) nV_scl nV_sep (s := s) (fun ω w => T.L (d ω + dd ω) + T.Φ (w, d ω + dd ω)) v hρ hab hv
      (fun F G D hD hF hG hFG => (lipX T hCl hCn hc0 hc1 hc2 hx hs hD (X := fun ω => (F ω, d ω + dd ω)) (Y := fun ω => (G ω, d ω + dd ω)) (nX_iff.2 ⟨hF, hdt⟩) (nX_iff.2 ⟨hG, hdt⟩)
        (nX_iff.2 ⟨hFG, N_const_zero nD_scl (fun ω => sub_self _) hD.le⟩)).congr fun ω => by abel)
      (by
        have e1 := lipX T hCl hCn hc0 hc1 hc2 hx hs hσ' (X := fun ω => (v ω, d ω + dd ω)) (Y := fun ω => (v ω, d ω)) (nX_iff.2 ⟨hvc, hdt⟩) (nX_iff.2 ⟨hvc, hdc⟩)
          (nX_iff.2 ⟨N_const_zero hnV (fun ω => sub_self _) hσ, hdd.congr fun ω => by show d ω + dd ω - d ω = dd ω; abel⟩)
        refine (((T.L_bd s hs dd σ hσ hdd).add e1).congr fun ω => ?_).mono hnV (by linarith)
        have e2 : T.L (dd ω) = T.L (d ω + dd ω) - T.L (d ω) := by rw [T.L_sub]; congr 1; abel
        have e3 := hvE ω
        rw [e2]; nth_rewrite 2 [← e3]; abel)
    refine ⟨F, h1, h2, fun ω hr hdr => h3 {w | cV w = w} ω real_closed hr fun w hw => ?_⟩
    have hw' : cV w = w := hw
    show cV _ = _
    rw [cV_add, T.L_cj, T.Φ_cj, hw', hdr]

/-- two solutions are as close as their data. -/
theorem stab (hs : SysH N h g s) {v v' : s.Om → Vc M N} {d d' : s.Om → Dc M h} {e : ℝ} (he : 0 < e) (hv : (nV M N h).N s v c) (hv' : (nV M N h).N s v' c) (hd : (nD M N h).N s d c) (hd' : (nD M N h).N s d' c)
    (hE : ∀ ω, T.L (d ω) + T.Φ (v ω, d ω) = v ω) (hE' : ∀ ω, T.L (d' ω) + T.Φ (v' ω, d' ω) = v' ω) (hdd : (nD M N h).N s (fun ω => d ω - d' ω) e) : (nV M N h).N s (fun ω => v ω - v' ω) (2 * (Cl + 1) * e) := by
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  have key : ∀ k : ℕ, (nV M N h).N s (fun ω => v ω - v' ω) (2 * c * (1 / 2) ^ k + 2 * (Cl + 1) * e) := by
    intro k
    induction k with
    | zero => exact (hv.sub hv').mono hnV (by have : 0 ≤ (Cl + 1) * e := by positivity
                                              simp only [pow_zero]; linarith)
    | succ k ih =>
      have hB : e ≤ 2 * c * (1 / 2) ^ k + 2 * (Cl + 1) * e := by have : 0 ≤ Cl * e := by positivity
                                                                 have : 0 < c * (1 / 2) ^ k := by positivity
                                                                 linarith
      have h1 := lipX T hCl hCn hc0 hc1 hc2 hx hs (D := 2 * c * (1 / 2) ^ k + 2 * (Cl + 1) * e) (by linarith) (X := fun ω => (v ω, d ω)) (Y := fun ω => (v' ω, d' ω)) (nX_iff.2 ⟨hv, hd⟩) (nX_iff.2 ⟨hv', hd'⟩)
        (nX_iff.2 ⟨ih, hdd.mono nD_scl hB⟩)
      refine (((T.L_bd s hs _ e he.le hdd).add h1).congr fun ω => ?_).mono hnV ?_
      · rw [← T.L_sub]; nth_rewrite 1 [← hE ω]; nth_rewrite 1 [← hE' ω]; abel
      · rw [pow_succ]; linarith
  intro j
  refine ToP.NB_lim (fun k => key k j) (fun ω => tendsto_const_nhds) ?_
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 * c)
  have h2 := (h1.add_const (2 * (Cl + 1) * e)).mul_const ((nV M N h).scl j)
  simpa using h2

theorem uniq (hs : SysH N h g s) {v v' : s.Om → Vc M N} {d : s.Om → Dc M h} (hv : (nV M N h).N s v c) (hv' : (nV M N h).N s v' c) (hd : (nD M N h).N s d c)
    (hE : ∀ ω, T.L (d ω) + T.Φ (v ω, d ω) = v ω) (hE' : ∀ ω, T.L (d ω) + T.Φ (v' ω, d ω) = v' ω) (ω : s.Om) : v ω = v' ω := by
  have h1 : ∀ e : ℝ, 0 < e → (nV M N h).N s (fun ω => v ω - v' ω) (2 * (Cl + 1) * e) := fun e he =>
    stab T hCl hCn hc0 hc1 hc2 hx hs he hv hv' hd hd hE hE' (N_const_zero nD_scl (fun ω => sub_self _) he.le)
  have h2 : ‖v ω - v' ω‖ ≤ 0 := nV_sep (h := h) _ _ le_rfl fun j => by
    refine le_of_mu (c := 2 * (Cl + 1)) (by positivity) fun e he => ?_
    refine ((h1 e he j).norm_le ω).trans ?_
    rw [zero_add]; exact mul_le_of_le_one_right (by positivity) (nV_scl j).2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-! ## holomorphic dependence -/

theorem hol (hg : 0 ≤ g) {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {v : (Fin n → ℂ) → Vc M N} {d : (Fin n → ℂ) → Dc M h} (hv : ∀ z ∈ U, (nV M N h).N (SysPt _) (fun _ => v z) (c / 2))
    (hd : ∀ z ∈ U, (nD M N h).N (SysPt _) (fun _ => d z) c) (hE : ∀ z ∈ U, T.L (d z) + T.Φ (v z, d z) = v z) (hdd : DifferentiableOn ℂ d U) : DifferentiableOn ℂ v U := by
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  have hs : SysH N h g (SysPt (Si (side M N))) := fun q q' S => by
    show (1 : ℝ) ≤ 1 * Real.exp _ * 1
    rw [one_mul, mul_one]; exact Real.one_le_exp (by positivity)
  have h0 := lu_pos (N := N) (h := h)
  have h01 := lu_le (N := N) (h := h)
  have ω₀ : (SysPt (Si (side M N))).Om := fun i => i.elim
  have hvc : ∀ z ∈ U, (nV M N h).N (SysPt _) (fun _ => v z) c := fun z hz => (hv z hz).mono hnV (by linarith)
  intro z₀ hz₀
  have hUn : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  -- Lipschitz bound
  have hLip : ∀ z ∈ U, ‖v z - v z₀‖ ≤ 2 * (Cl + 1) / lu N h * ‖d z - d z₀‖ := by
    intro z hz
    refine le_of_mu (c := 2 * (Cl + 1) / lu N h) (by positivity) fun μ hμ => ?_
    have hdn : (nD M N h).N (SysPt _) (fun _ => d z - d z₀) ((‖d z - d z₀‖ + μ) / lu N h) := fun j => by
      refine (Sys.NB.const _ _).mono ?_
      have e1 : ‖(nD M N h).E j (d z - d z₀)‖ ≤ ‖d z - d z₀‖ := by
        rcases j with x | x | ⟨x, μ⟩
        · exact (norm_le_pi_norm (d z - d z₀).1 _).trans (norm_fst_le _)
        · exact (norm_le_pi_norm (d z - d z₀).2.1 _).trans ((norm_fst_le _).trans (norm_snd_le _))
        · exact (norm_le_pi_norm (d z - d z₀).2.2 _).trans ((norm_snd_le _).trans (norm_snd_le _))
      show _ ≤ (‖d z - d z₀‖ + μ) / lu N h * lu N h
      rw [div_mul_cancel₀ _ h0.ne']; linarith
    have h1 := stab T hCl hCn hc0 hc1 hc2 hx hs (by positivity) (hvc z hz) (hvc z₀ hz₀) (hd z hz) (hd z₀ hz₀) (fun _ => hE z hz) (fun _ => hE z₀ hz₀) hdn
    refine nV_sep (h := h) _ _ (by positivity) fun j => ((h1 j).norm_le ω₀).trans ((mul_le_of_le_one_right (by positivity) (nV_scl j).2).trans (le_of_eq ?_))
    field_simp
  let Tm : Vc M N × Dc M h → Vc M N := fun p => T.L p.2 + T.Φ p
  have hTm : Differentiable ℂ Tm := (T.L_diff.comp differentiable_snd).add T.Φ_diff
  set p₀ : Vc M N × Dc M h := (v z₀, d z₀) with hp₀
  obtain ⟨T', hT'⟩ := hTm p₀
  -- the derivative in the fields has no fixed vector
  have hfix : ∀ u : Vc M N, T' (u, 0) = u → u = 0 := by
    intro u hu
    have half : ∀ m : ℝ, 0 < m → (nV M N h).N (SysPt _) (fun _ => u) m → (nV M N h).N (SysPt _) (fun _ => u) (m / 2) := by
      intro m hm hum j
      refine (Sys.NB.const _ _).mono ?_
      have hlim := hT'.lim (u, 0) (c := fun k : ℕ => (k : ℂ)) (l := Filter.atTop) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      rw [hu] at hlim
      have hlim2 := (((LinearMap.continuous_of_finiteDimensional ((nV M N h).E j)).tendsto _).comp hlim).norm
      refine le_of_tendsto hlim2 ?_
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * m / c)
      filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with k hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hk2 : 2 * m / c < k := hk₀.trans_le (by exact_mod_cast (by omega : k₀ ≤ k))
      have hk0 : (0 : ℝ) < k := by linarith
      have hmk : m / k ≤ c / 2 := by rw [div_le_iff₀ hk0]; rw [div_lt_iff₀ hc0] at hk2; linarith
      have e1 : p₀ + ((k : ℂ))⁻¹ • ((u, 0) : Vc M N × Dc M h) = (v z₀ + ((k : ℂ))⁻¹ • u, d z₀) := by rw [hp₀, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      have hku : (nV M N h).N (SysPt _) (fun _ => ((k : ℂ))⁻¹ • u) (m / k) := fun j => by
        refine (((hum j).const_mul ((k : ℂ))⁻¹).congr fun ω => by rw [map_smul]; rfl).mono (le_of_eq ?_)
        rw [norm_inv, Complex.norm_natCast]; field_simp
      have h2 := lipX T hCl hCn hc0 hc1 hc2 hx hs (D := m / k) (by positivity) (X := fun _ => (v z₀ + ((k : ℂ))⁻¹ • u, d z₀)) (Y := fun _ => p₀)
        (nX_iff.2 ⟨((hv z₀ hz₀).add hku).mono hnV (by linarith), hd z₀ hz₀⟩) (nX_iff.2 ⟨hvc z₀ hz₀, hd z₀ hz₀⟩)
        (nX_iff.2 ⟨hku.congr fun ω => by show v z₀ + ((k : ℂ))⁻¹ • u - v z₀ = _; abel, N_const_zero nD_scl (fun ω => sub_self _) (by positivity)⟩)
      have h3 := (h2 j).norm_le ω₀
      show ‖(nV M N h).E j ((k : ℂ) • (Tm (p₀ + ((k : ℂ))⁻¹ • (u, 0)) - Tm p₀))‖ ≤ _
      have e2 : Tm (p₀ + ((k : ℂ))⁻¹ • ((u, 0) : Vc M N × Dc M h)) - Tm p₀ = T.Φ (v z₀ + ((k : ℂ))⁻¹ • u, d z₀) - T.Φ p₀ := by
        rw [e1]; simp only [Tm, hp₀]; abel
      rw [e2, map_smul, smul_eq_mul, norm_mul, Complex.norm_natCast]
      calc _ ≤ (k : ℝ) * (m / k / 2 * (nV M N h).scl j) := mul_le_mul_of_nonneg_left h3 hk0.le
        _ = _ := by field_simp
    have hu0 : (nV M N h).N (SysPt _) (fun _ => u) (2 * (‖u‖ + 1) / lu N h ^ 2) := fun j => by
      refine (Sys.NB.const _ _).mono ?_
      have f1 : ∀ x, ‖u.1 x‖ ≤ ‖u‖ := fun x => (norm_le_pi_norm u.1 _).trans (norm_fst_le _)
      have f2 : ∀ x, ‖u.2.1 x‖ ≤ ‖u‖ := fun x => (norm_le_pi_norm u.2.1 _).trans ((norm_fst_le _).trans (norm_snd_le _))
      have f3 : ∀ x, ‖u.2.2 x‖ ≤ ‖u‖ := fun x => (norm_le_pi_norm u.2.2 _).trans ((norm_snd_le _).trans (norm_snd_le _))
      have e1 : ‖(nV M N h).E j u‖ ≤ 2 * ‖u‖ := by
        have hu1 := norm_nonneg u
        rcases j with x | x | ⟨x, ν⟩ | ⟨x, ν⟩ | b | ⟨b, ν⟩
        · exact (f1 x).trans (by linarith)
        · exact (f2 x).trans (by linarith)
        · exact (norm_sub_le _ _).trans (by linarith [f1 x, f1 (x + ev _ ν)])
        · exact (norm_sub_le _ _).trans (by linarith [f2 x, f2 (x + ev _ ν)])
        · exact (f3 b).trans (by linarith)
        · exact (norm_sub_le _ _).trans (by linarith [f3 b, f3 (b.1 + ev _ ν, b.2)])
      have e2 : lu N h ^ 2 ≤ (nV M N h).scl j := by
        have : lu N h ^ 2 ≤ lu N h := by nlinarith
        rcases j with _ | _ | _ | _ | _ | _ <;> first | exact this | exact le_rfl
      have e3 : 2 * (‖u‖ + 1) = 2 * (‖u‖ + 1) / lu N h ^ 2 * lu N h ^ 2 := by field_simp
      calc _ ≤ 2 * (‖u‖ + 1) := by linarith
        _ = _ := e3
        _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
    set m₀ := 2 * (‖u‖ + 1) / lu N h ^ 2 with hm₀
    have hm₀' : 0 < m₀ := by positivity
    have huk : ∀ k : ℕ, (nV M N h).N (SysPt _) (fun _ => u) (m₀ * (1 / 2) ^ k) := by
      intro k
      induction k with
      | zero => simpa using hu0
      | succ k ih => exact (half _ (by positivity) ih).mono hnV (le_of_eq (by rw [pow_succ]; ring))
    have hz : ∀ j, (nV M N h).E j u = 0 := fun j => by
      refine NB_zero (s := SysPt _) (f := fun _ => (nV M N h).E j u) (fun k => huk k j) ?_ ω₀
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul m₀).mul_const ((nV M N h).scl j)
      simpa using this
    exact norm_le_zero_iff.1 (nV_sep (h := h) _ _ le_rfl fun j => by rw [hz j, norm_zero])
  -- the inverse
  let A : Vc M N →ₗ[ℂ] Vc M N := (T' : Vc M N × Dc M h →ₗ[ℂ] Vc M N).comp (LinearMap.inl ℂ _ _)
  have hA : ∀ u, A u = T' (u, 0) := fun u => rfl
  have hinj : Function.Injective (LinearMap.id - A : Vc M N →ₗ[ℂ] Vc M N) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine hfix u ?_
    have : u - A u = 0 := hu
    rw [← hA]; exact (sub_eq_zero.1 this).symm
  let S : Vc M N →L[ℂ] Vc M N := LinearMap.toContinuousLinearMap (LinearEquiv.ofInjectiveEndo _ hinj).symm.toLinearMap
  have hS : ∀ u, S (u - A u) = u := fun u => (LinearEquiv.ofInjectiveEndo _ hinj).symm_apply_apply u
  obtain ⟨d', hd'⟩ := (hdd z₀ hz₀).differentiableAt hUn
  -- the orders of magnitude
  have o1 : (fun z => d z - d z₀) =O[𝓝 z₀] fun z => z - z₀ := hd'.isBigO_sub
  have o2 : (fun z => v z - v z₀) =O[𝓝 z₀] fun z => d z - d z₀ := by
    refine Asymptotics.IsBigO.of_bound (2 * (Cl + 1) / lu N h) ?_
    filter_upwards [hUn] with z hz using hLip z hz
  have o3 : (fun z => ((v z, d z) : Vc M N × Dc M h) - p₀) =O[𝓝 z₀] fun z => z - z₀ := (o2.trans o1).prod_left o1
  have o4 : Filter.Tendsto (fun z => ((v z, d z) : Vc M N × Dc M h)) (𝓝 z₀) (𝓝 p₀) := by
    have h1 : Filter.Tendsto (fun z : Fin n → ℂ => z - z₀) (𝓝 z₀) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 Filter.tendsto_id
    have h2 := (o3.trans_tendsto h1).add_const p₀
    simpa using h2
  have o5 := (hT'.isLittleO.comp_tendsto o4).trans_isBigO o3
  have o6 : (fun z => (Tm (v z, d z) - Tm p₀ - T' ((v z, d z) - p₀)) + T' (0, d z - d z₀ - d' (z - z₀))) =o[𝓝 z₀] fun z => z - z₀ := by
    refine o5.add ?_
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun z => d z - d z₀ - d' (z - z₀)) ?_ hd'.isLittleO
    refine Asymptotics.IsBigO.of_bound ‖T'‖ (Filter.Eventually.of_forall fun z => (T'.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rw [Prod.norm_mk, norm_zero]; exact max_le (norm_nonneg _) le_rfl
  have o7 := (S.isBigO_comp (fun z => (Tm (v z, d z) - Tm p₀ - T' ((v z, d z) - p₀)) + T' (0, d z - d z₀ - d' (z - z₀))) (𝓝 z₀)).trans_isLittleO o6
  have hder : HasFDerivAt v (S.comp ((T'.comp (ContinuousLinearMap.inr ℂ _ _)).comp d')) z₀ := by
    refine HasFDerivAt.of_isLittleO (o7.congr' ?_ Filter.EventuallyEq.rfl)
    filter_upwards [hUn] with z hz
    have e1 : Tm (v z, d z) = v z := hE z hz
    have e2 : Tm p₀ = v z₀ := hE z₀ hz₀
    have e3 : T' ((v z, d z) - p₀) = A (v z - v z₀) + T' (0, d z - d z₀) := by
      rw [hA, ← map_add]; congr 1
      rw [hp₀, Prod.mk_sub_mk, Prod.mk_add_mk, add_zero, zero_add]
    have e4 : T' (0, d z - d z₀ - d' (z - z₀)) = T' (0, d z - d z₀) - T' (0, d' (z - z₀)) := by
      rw [← map_sub]; congr 1
      exact Prod.ext (by simp) rfl
    have e5 : Tm (v z, d z) - Tm p₀ - T' ((v z, d z) - p₀) + T' (0, d z - d z₀ - d' (z - z₀)) = ((v z - v z₀) - A (v z - v z₀)) - T' (0, d' (z - z₀)) := by
      rw [e1, e2, e3, e4]; abel
    show S _ = _
    rw [e5, map_sub, hS]; rfl
  exact hder.differentiableAt.differentiableWithinAt

end

end

end MiP
end PaperLean

end

/-! # Part Z: the constants and the theorems -/

section

open Finset
open scoped BigOperators Classical Topology

namespace PaperLean
namespace MiP

noncomputable section

open NewLeanP5 (cd dT)

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc x₀ : ℝ}

theorem FBd.mono' {F : s.Om → FF M N} {c c' : ℝ} (H : FBd N h s F c) (hc : c ≤ c') : FBd N h s F c' where
  ψ_le x := (H.ψ_le x).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  ψ'_le x := (H.ψ'_le x).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  dψ_le b := (H.dψ_le b).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  dψ'_le b := (H.dψ'_le b).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  α_le b := (H.α_le b).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  dα_le b ν := (H.dα_le b ν).mono (mul_le_mul_of_nonneg_right hc (by positivity))

theorem FCl.mono' {F F' : s.Om → FF M N} {c c' : ℝ} (H : FCl N h s F F' c) (hc : c ≤ c') : FCl N h s F F' c' where
  ψ_le x := (H.ψ_le x).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  ψ'_le x := (H.ψ'_le x).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  dψ_le b := (H.dψ_le b).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  dψ'_le b := (H.dψ'_le b).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  α_le b := (H.α_le b).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  dα_le b ν := (H.dα_le b ν).mono (mul_le_mul_of_nonneg_right hc (by positivity))

theorem FBd.addCl {F F' : s.Om → FF M N} {c c' : ℝ} (H : FBd N h s F c) (H' : FCl N h s F' F c') : FBd N h s F' (c + c') where
  ψ_le x := (((H.ψ_le x).add (H'.ψ_le x)).congr fun ω => by ring).mono (le_of_eq (by ring))
  ψ'_le x := (((H.ψ'_le x).add (H'.ψ'_le x)).congr fun ω => by ring).mono (le_of_eq (by ring))
  dψ_le b := (((H.dψ_le b).add (H'.dψ_le b)).congr fun ω => by ring).mono (le_of_eq (by ring))
  dψ'_le b := (((H.dψ'_le b).add (H'.dψ'_le b)).congr fun ω => by ring).mono (le_of_eq (by ring))
  α_le b := (((H.α_le b).add (H'.α_le b)).congr fun ω => by ring).mono (le_of_eq (by ring))
  dα_le b ν := (((H.dα_le b ν).add (H'.dα_le b ν)).congr fun ω => by ring).mono (le_of_eq (by ring))

theorem sysPt_H (hg : 0 ≤ g) : SysH N h g (SysPt (Si (side M N))) := fun q q' S => by
  show (1 : ℝ) ≤ 1 * Real.exp _ * 1
  rw [one_mul, mul_one]; exact Real.one_le_exp (by positivity)

/-- the data of a critical configuration are determined by the configuration. -/
theorem crit_data [LamR] (hhN : h ≤ N) {K : GKer M N δ Mc} {F : FF M N} (d d' : Dc M h) (H : Crit K h x₀ F d.1 d.2.1 d.2.2) (H' : Crit K h x₀ F d'.1 d'.2.1 d'.2.2) : d = d' := by
  have e3 : d.2.2 = d'.2.2 := H.avg.symm.trans H'.avg
  rcases eq_or_lt_of_le hhN with rfl | hlt
  · refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) e3)
    · have h1 := (H.top rfl (lft hhN y)).1; have h2 := (H'.top rfl (lft hhN y)).1
      rw [prj_lft] at h1 h2; rw [h1, h2]
    · have h1 := (H.top rfl (lft hhN y)).2; have h2 := (H'.top rfl (lft hhN y)).2
      rw [prj_lft] at h1 h2; rw [h1, h2]
  · have hpc : (pc N h : ℂ) ≠ 0 := by
      have h1 := pc_bd hlt; have h2 := lu_pos (N := N) (h := h)
      have : 0 < pc N h := lt_of_lt_of_le (by positivity) h1.1
      exact_mod_cast this.ne'
    have key : ∀ (α : Bf M N) (ψ ψ' : Sc M N) (ζ ζ' : Sc M h), (∀ x, eqS h x₀ α ψ ψ' ζ x = 0) → (∀ x, eqS h x₀ α ψ ψ' ζ' x = 0) → ζ = ζ' := by
      intro α ψ ψ' ζ ζ' h1 h2
      funext y
      have e1 := h1 (lft hhN y); have e2 := h2 (lft hhN y)
      unfold eqS at e1 e2
      have e4 : ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) = (pc N h : ℂ) := rfl
      rw [prj_lft, e4] at e1 e2
      have e5 : (pc N h : ℂ) * Complex.exp (-Complex.I * th N h α (lft hhN y)) * (ζ y - ζ' y) = 0 := by linear_combination e2 - e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 e5).resolve_left (mul_ne_zero hpc (Complex.exp_ne_zero _)))
    exact Prod.ext (key _ _ _ _ _ (fun x => (H.sca hlt x).1) fun x => (H'.sca hlt x).1) (Prod.ext (key _ _ _ _ _ (fun x => (H.sca hlt x).2) fun x => (H'.sca hlt x).2) e3)

/-- the constants of Lemma 6.3 from the constants of the map. -/
structure Cst [LamR] (Cl Cn c c₀ c₂ Cm : ℝ) : Prop where
  Cl1 : 0 ≤ Cl
  Cn0 : 0 ≤ Cn
  c_pos : 0 < c
  c_le : 10000 * c ≤ 1
  c_lam : 10000 * (lamHi * c) ≤ 1
  c_Cn : 16 * Cn * c ≤ 1
  c0 : c₀ = c / 5000
  Cm_eq : Cm = 20 * (Cl + 1)
  c2_pos : 0 < c₂
  c2 : Cm * c₂ = c₀ / 25

theorem Cst.c2_le [LamR] {Cl Cn c c₀ c₂ Cm : ℝ} (H : Cst Cl Cn c c₀ c₂ Cm) : c₂ ≤ c₀ / 25 := by
  have h1 := H.c2; have h2 := H.Cm_eq; have h3 := H.Cl1; have h4 := H.c2_pos
  rw [← h1]; nlinarith

section
variable [LamR]
variable {Cl Cn c c₀ c₂ Cm : ℝ} (H : Cst Cl Cn c c₀ c₂ Cm) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hhN : h ≤ N) {K : GKer M N δ Mc} (T : TM K h x₀ g Cl Cn) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ c₂)
include H hg hg1 hhN T hx0 hx

/-- the norms of a critical family with bounds `c' ≥ c₀/5`, and of its data. -/
theorem of_crit (hs : SysH N h g s) {F : s.Om → FF M N} {ζ ζ' : s.Om → Sc M h} {a : s.Om → Bf M h} {c' : ℝ} (hc' : c₀ / 5 ≤ c') (hc'1 : c' ≤ c₀) (hF : FBd N h s F c')
    (hE : ∀ ω, Crit K h x₀ (F ω) (ζ ω) (ζ' ω) (a ω)) : (nV M N h).N s (fun ω => ofF (F ω)) (7 * c') ∧ (nD M N h).N s (fun ω => (ζ ω, ζ' ω, a ω)) (2100 * c') ∧
      ∀ ω, T.L (ζ ω, ζ' ω, a ω) + T.Φ (ofF (F ω), (ζ ω, ζ' ω, a ω)) = ofF (F ω) := by
  have h1 := H.c_pos; have h2 := H.c_le; have h3 := H.c0; have h4 := H.c2_le
  have hc0 : 0 < c₀ := by rw [h3]; positivity
  have a1 := of_fbd hs hg hg1 hhN (c := c') (by linarith) (by linarith) hF
  refine ⟨a1, ?_, fun ω => (T.crit (ofF (F ω)) (ζ ω, ζ' ω, a ω)).1 (hE ω)⟩
  exact (dat_NB hs hg hg1 hhN K (d := fun ω => (ζ ω, ζ' ω, a ω)) (c := 7 * c') (by linarith)
    (by have a2 := H.c_lam; have a3 := mul_le_mul_of_nonneg_left (hc'1.trans h3.le) lamHi_pos.le; have a4 := mul_nonneg lamHi_pos.le h1.le; linarith) hx0 (by linarith) a1 hE).mono nD_scl (by linarith)

theorem exF1 (hs : SysH N h g s) (ζ ζ' : s.Om → Sc M h) (a : s.Om → Bf M h) (τ : ℝ) (hτ : 0 ≤ τ) (hτ2 : τ ≤ c₂) (hD : DBd N h s ζ ζ' a τ) :
    ∃ F : s.Om → FF M N, (∀ ω, Crit K h x₀ (F ω) (ζ ω) (ζ' ω) (a ω)) ∧ FBd N h s F (Cm * τ) ∧ ∀ ω, DReal (ζ ω) (ζ' ω) (a ω) → (F ω).Real := by
  have h1 := H.c_pos; have h2 := H.c_le; have h3 := H.c0; have h4 := H.c2_le; have h5 := H.Cl1; have h6 := H.Cm_eq; have h7 := H.c2
  have hc0 : 0 < c₀ := by rw [h3]; positivity
  have hCτ : 20 * ((Cl + 1) * τ) ≤ c₀ / 25 := by
    have : Cm * τ ≤ Cm * c₂ := mul_le_mul_of_nonneg_left hτ2 (by rw [h6]; positivity)
    rw [h7, h6] at this; linarith
  have hCτ0 : 0 ≤ (Cl + 1) * τ := by positivity
  have hL0 : T.L 0 = 0 := by have := T.L_sub 0 0; rw [sub_self, sub_self] at this; exact this.symm
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  obtain ⟨v, e1, e2, e3⟩ := disp T H.Cl1 H.Cn0 h1 (by linarith) H.c_Cn (by linarith) hhN hs (v := fun _ => 0) (d := fun _ => 0) (dd := fun ω => (ζ ω, ζ' ω, a ω)) (a := 0) (b := 0) (σ := τ)
    (N_const_zero hnV (fun _ => rfl) le_rfl) (fun ω => by rw [hL0, T.Φ_zero, add_zero]) (N_const_zero nD_scl (fun _ => rfl) le_rfl) (dbd_iff.1 hD) hτ (by linarith) le_rfl (by linarith)
  simp only [zero_add, sub_zero] at e1 e2 e3
  refine ⟨fun ω => toF (v ω), fun ω => (T.crit (v ω) (ζ ω, ζ' ω, a ω)).2 (e1 ω), ?_, fun ω hr => ?_⟩
  · exact FBd.mono' (fbd_of hs hg hg1 hhN (by positivity) (by linarith) e2) (by rw [h6]; linarith)
  · refine (real_iff (v ω)).2 (e3 ω ?_ (dreal_cD hr))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [cV, cj]

theorem unF1 {F F' : FF M N} {ζ ζ' : Sc M h} {a : Bf M h} (hE : Crit K h x₀ F ζ ζ' a) (hE' : Crit K h x₀ F' ζ ζ' a) (hF : FBd N h (SysPt _) (fun _ => F) c₀) (hF' : FBd N h (SysPt _) (fun _ => F') c₀) : F = F' := by
  have h1 := H.c_pos; have h2 := H.c_le; have h3 := H.c0; have h4 := H.c2_le
  have hc0 : 0 < c₀ := by rw [h3]; positivity
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  have hs := sysPt_H (M := M) (N := N) (h := h) hg
  obtain ⟨a1, a2, a3⟩ := of_crit H hg hg1 hhN T hx0 hx hs (by linarith) le_rfl hF fun _ => hE
  obtain ⟨b1, b2, b3⟩ := of_crit H hg hg1 hhN T hx0 hx hs (by linarith) le_rfl hF' fun _ => hE'
  have := uniq T H.Cl1 H.Cn0 h1 (by linarith) H.c_Cn (by linarith) hs (a1.mono hnV (by linarith)) (b1.mono hnV (by linarith)) (a2.mono nD_scl (by linarith)) a3 b3 fun i => i.elim
  exact congrArg toF this

theorem exF3 (hs : SysH N h g s) (F : s.Om → FF M N) (ζ ζ' : s.Om → Sc M h) (a : s.Om → Bf M h) (hE : ∀ ω, Crit K h x₀ (F ω) (ζ ω) (ζ' ω) (a ω)) (hF : FBd N h s F (c₀ / 5)) :
    DBd N h s ζ ζ' a Cm ∧ ∀ (dζ dζ' : s.Om → Sc M h) (da : s.Om → Bf M h) (σ : ℝ), 0 ≤ σ → σ ≤ c₂ → DBd N h s dζ dζ' da σ →
      ∃ F' : s.Om → FF M N, (∀ ω, Crit K h x₀ (F' ω) (ζ ω + dζ ω) (ζ' ω + dζ' ω) (a ω + da ω)) ∧ FCl N h s F' F (Cm * σ) ∧ FBd N h s F' (c₀ / 5 + Cm * σ) ∧
        ∀ ω, (F ω).Real → DReal (dζ ω) (dζ' ω) (da ω) → (F' ω).Real := by
  have h1 := H.c_pos; have h2 := H.c_le; have h3 := H.c0; have h4 := H.c2_le; have h5 := H.Cl1; have h6 := H.Cm_eq; have h7 := H.c2
  have hc0 : 0 < c₀ := by rw [h3]; positivity
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  obtain ⟨a1, a2, a3⟩ := of_crit H hg hg1 hhN T hx0 hx hs le_rfl (by linarith) hF hE
  refine ⟨dbd_iff.2 (a2.mono nD_scl (by linarith)), fun dζ dζ' da σ hσ hσ2 hD => ?_⟩
  have hCτ : 20 * ((Cl + 1) * σ) ≤ c₀ / 25 := by
    have : Cm * σ ≤ Cm * c₂ := mul_le_mul_of_nonneg_left hσ2 (by rw [h6]; positivity)
    rw [h7, h6] at this; linarith
  have hCτ0 : 0 ≤ (Cl + 1) * σ := by positivity
  obtain ⟨v, e1, e2, e3⟩ := disp T H.Cl1 H.Cn0 h1 (by linarith) H.c_Cn (by linarith) hhN hs (v := fun ω => ofF (F ω)) (d := fun ω => (ζ ω, ζ' ω, a ω)) (dd := fun ω => (dζ ω, dζ' ω, da ω)) (σ := σ)
    a1 a3 a2 (dbd_iff.1 hD) hσ (by linarith) (by linarith) (by linarith)
  have hv : (nV M N h).N s v c := ((e2.add a1).congr fun ω => by abel).mono hnV (by linarith)
  have hcl : FCl N h s (fun ω => toF (v ω)) F (Cm * σ) := FCl.mono' (fcl_of hs hg hg1 hhN h1.le (by linarith) (by positivity) (by linarith) (a1.mono hnV (by linarith)) hv e2) (by rw [h6]; linarith)
  refine ⟨fun ω => toF (v ω), fun ω => (T.crit (v ω) (ζ ω + dζ ω, ζ' ω + dζ' ω, a ω + da ω)).2 (e1 ω), hcl, FBd.addCl hF hcl, fun ω hr hdr => ?_⟩
  refine (real_iff (v ω)).2 (e3 ω ((real_iff (ofF (F ω))).1 hr) ?_)
  -- the data of a real solution are real
  have r1 := (real_iff (ofF (F ω))).1 hr
  have r2 : cD (ζ ω, ζ' ω, a ω) = (ζ ω, ζ' ω, a ω) := by
    -- the data are determined by the configuration
    have c1 : Crit K h x₀ (F ω) (cD (ζ ω, ζ' ω, a ω)).1 (cD (ζ ω, ζ' ω, a ω)).2.1 (cD (ζ ω, ζ' ω, a ω)).2.2 := by
      have := (T.crit (ofF (F ω)) (cD (ζ ω, ζ' ω, a ω))).2 (by
        have e := congrArg cV (a3 ω)
        rwa [cV_add, T.L_cj, T.Φ_cj, r1] at e)
      exact this
    exact crit_data hhN (cD (ζ ω, ζ' ω, a ω)) (ζ ω, ζ' ω, a ω) c1 (hE ω)
  have r3 := dreal_cD hdr
  have r4 : cD ((ζ ω, ζ' ω, a ω) + (dζ ω, dζ' ω, da ω)) = cD (ζ ω, ζ' ω, a ω) + cD (dζ ω, dζ' ω, da ω) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [cD, cj]
  exact r4.trans (by rw [r2, r3])

theorem exHol {n : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → FF M N} {ζ ζ' : (Fin n → ℂ) → Sc M h} {a : (Fin n → ℂ) → Bf M h} (hU : IsOpen U)
    (hE : ∀ z ∈ U, Crit K h x₀ (F z) (ζ z) (ζ' z) (a z) ∧ FBd N h (SysPt _) (fun _ => F z) (c₀ / 2))
    (hζ : ∀ y, DifferentiableOn ℂ (fun z => ζ z y) U ∧ DifferentiableOn ℂ (fun z => ζ' z y) U) (ha : ∀ b, DifferentiableOn ℂ (fun z => a z b) U) :
    (∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) ∧ ∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U := by
  have h1 := H.c_pos; have h2 := H.c_le; have h3 := H.c0; have h4 := H.c2_le
  have hc0 : 0 < c₀ := by rw [h3]; positivity
  have hnV : ∀ j, 0 ≤ (nV M N h).scl j := fun j => (nV_scl j).1
  have hs := sysPt_H (M := M) (N := N) (h := h) hg
  have hz := fun z (hz : z ∈ U) => of_crit H hg hg1 hhN T hx0 hx hs (F := fun _ => F z) (ζ := fun _ => ζ z) (ζ' := fun _ => ζ' z) (a := fun _ => a z) (c' := c₀ / 2) (by linarith) (by linarith) (hE z hz).2 fun _ => (hE z hz).1
  have hv := hol T H.Cl1 H.Cn0 h1 (by linarith) H.c_Cn (by linarith) hg hU (v := fun z => ofF (F z)) (d := fun z => (ζ z, ζ' z, a z)) (fun z hzU => (hz z hzU).1.mono hnV (by linarith))
    (fun z hzU => (hz z hzU).2.1.mono nD_scl (by linarith)) (fun z hzU => (hz z hzU).2.2 fun i => i.elim)
    ((differentiableOn_pi.2 fun y => (hζ y).1).prodMk ((differentiableOn_pi.2 fun y => (hζ y).2).prodMk (differentiableOn_pi.2 ha)))
  exact ⟨fun x => ⟨differentiableOn_pi.1 hv.fst x, differentiableOn_pi.1 hv.snd.fst x⟩, fun b => differentiableOn_pi.1 hv.snd.snd b⟩

end

end

end MiP
end PaperLean

end

namespace PaperLean

open MiP

/-- the printed inputs give the constants of Lemma 6.3 for every small rate, with the holomorphic dependence on the data. -/
theorem minAllHol [LamR] : LitScalar → ∀ (δ Mc : ℝ), 0 < δ → 1 ≤ Mc → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ → ∃ k : MinC, MinF1 δ Mc g k ∧ MinF3 δ Mc g k ∧ MinHol δ Mc k := by
  intro hL δ Mc hδ hMc
  obtain ⟨M₁, δ₀, C, hM₁, hδ₀, hC, HS⟩ := scalarG hL
  refine ⟨min 1 (min (δ / 2) (δ₀ / 2)), by positivity, fun g hg hg0 => ?_⟩
  have hg1 : g ≤ 1 := hg0.trans (min_le_left _ _)
  have hgδ : g ≤ δ / 2 := hg0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgδ₀ : g ≤ δ₀ / 2 := hg0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMc0 : 0 ≤ Mc := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hcK := cK_nonneg (δ := δ) hMc0
  have hCl : 0 ≤ Clin δ Mc C := by unfold Clin; positivity
  have hL0 := lamHi_pos
  have hCn : 0 ≤ Cnl δ Mc C := by unfold Cnl; positivity
  have tm : ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → Nonempty (TM K h x₀ g (Clin δ Mc C) (Cnl δ Mc C)) := by
    intro M N h _ hM hhN K x₀ hx0
    rcases eq_or_lt_of_le hhN with rfl | hlt
    · exact tm_top hg.le hg1 K x₀ hC0 hMc0
    · obtain ⟨S⟩ := HS g hg.le hg1 hgδ₀ M N h hM hlt
      exact tm_low hlt hg.le hg1 hgδ hδ K hx0 hC0 hMc0 S
  set c : ℝ := 1 / (lamHi * (10000 + 16 * Cnl δ Mc C)) with hc
  have hc0 : 0 < c := by positivity
  have hcD : lamHi * c * (10000 + 16 * Cnl δ Mc C) = 1 := by
    have e1 : 0 < 10000 + 16 * Cnl δ Mc C := by positivity
    rw [hc]; field_simp
  have hca : c ≤ lamHi * c := le_mul_of_one_le_left hc0.le one_le_lamHi
  have hcCn : 0 ≤ Cnl δ Mc C * (lamHi * c) := by positivity
  have hcCn' : Cnl δ Mc C * c ≤ Cnl δ Mc C * (lamHi * c) := mul_le_mul_of_nonneg_left hca hCn
  set Cm : ℝ := 20 * (Clin δ Mc C + 1) with hCm
  have hCm1 : 20 ≤ Cm := by linarith
  have H : Cst (Clin δ Mc C) (Cnl δ Mc C) c (c / 5000) (c / 5000 / 25 / Cm) Cm :=
    { Cl1 := hCl, Cn0 := hCn, c_pos := hc0, c_le := by linarith, c_lam := by linarith, c_Cn := by linarith, c0 := rfl, Cm_eq := hCm, c2_pos := by positivity, c2 := by field_simp }
  have hc2 := H.c2_le
  refine ⟨{ c₀ := c / 5000, c₁ := c / 5000 / 25 / Cm, c₂ := c / 5000 / 25 / Cm, Cm := Cm, M₁ := M₁, c₀_pos := by positivity, c₀_le := by linarith [H.c_le], c₀_lam := by linarith [H.c_lam], c₁_pos := H.c2_pos, c₂_pos := H.c2_pos,
            c₂_le := by linarith, Cm_le := by linarith, M₁_pos := hM₁, small := ⟨H.c2.le, H.c2.le⟩ }, ?_, ?_, ?_⟩
  · intro M N h _ hM hhN K x₀ hx0 hx
    obtain ⟨T⟩ := tm M N h hM hhN K x₀ hx0
    exact ⟨fun s hs ζ ζ' a τ hτ hτ2 hD => exF1 H hg.le hg1 hhN T hx0 hx hs ζ ζ' a τ hτ hτ2 hD, fun F F' ζ ζ' a h1 h2 h3 h4 => unF1 H hg.le hg1 hhN T hx0 hx h1 h2 h3 h4⟩
  · intro M N h _ hM hhN K x₀ hx0 hx s hs F ζ ζ' a hE hF
    obtain ⟨T⟩ := tm M N h hM hhN K x₀ hx0
    exact exF3 H hg.le hg1 hhN T hx0 hx hs F ζ ζ' a hE hF
  · intro M N h _ hM hhN K x₀ hx0 hx n U F ζ ζ' a hU hE hζ ha
    obtain ⟨T⟩ := tm M N h hM hhN K x₀ hx0
    exact exHol H hg.le hg1 hhN T hx0 hx hU hE hζ ha

/-- Lemma 6.3, existence, uniqueness, bounds, displacements. -/
theorem minAll [LamR] : MinAll := fun hL δ Mc hδ hMc => by
  obtain ⟨g₀, h1, h2⟩ := minAllHol hL δ Mc hδ hMc
  exact ⟨g₀, h1, fun g hg hg0 => by obtain ⟨k, k1, k2, -⟩ := h2 g hg hg0; exact ⟨k, k1, k2⟩⟩

end PaperLean

#print axioms PaperLean.minAll
#print axioms PaperLean.minAllHol
