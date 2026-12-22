import PaperNTs
import PaperRtwo

/-!
# The limit argument (E4): `LimNT`

`SrcCont`, `SrcDeriv` and the bound `‖Zbox (tsrc χ ψ)‖ ≤ 1 - c₃` for plateaus `χ` give `NonTriv Z` for every continuum limit `Z`.
Assume `S(Θa·a) = S(Θa) S(a)` for all `a` at positive times. `pol` (polarisation, two terms with the coefficients 1, ±1, i) and the invariance under time translations give `Z(f + g) = Z(f) Z(g)` for `f` before and `g` after a time plane (`fac`).
A plateau `χ` on `(0, δ₀)` is copied, shrunk by the even factor `n`, into the `n` slabs of length `δ₀/n` (`thin`); the modulus of `Z` at the sum of the copies does not depend on the signs (`prod_step`, with `Z(-f) = conj Z(f)`).
Signs +: `∫ (sum - χ)² ≤ 4 ε` (`plus_close`), so `Z` is close to `Z(tsrc χ ψ)` by `SrcCont`. Signs ±: the sum is the derivative of `small`, a function with support in `[0, δ₀]` and values in `[0, δ₀/n]` (`small_deriv`, `small_le`), so `|Z - 1| ≤ C δ₀/n` by `SrcDeriv`. For small `ε` and large `n` this contradicts `|Z(tsrc χ ψ)| ≤ 1 - c₃`.
Bounds that hold for all large boxes pass to the limits by `pass`.
-/

set_option autoImplicit false

open Finset MeasureTheory Filter Topology Higgs3dCurv HiggsBridge
open scoped BigOperators Classical

namespace PaperLean
namespace LimP

noncomputable section

/-! ## sources `tsrc φ ψ` -/

theorem smo_add {f g : ℝ → ℝ} (hf : Smo f) (hg : Smo g) : Smo (fun t => f t + g t) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem smo_cmul (c : ℝ) {f : ℝ → ℝ} (hf : Smo f) : Smo (fun t => c * f t) :=
  ⟨contDiff_const.mul hf.1, hf.2.mul_left (f := fun _ => c)⟩

theorem smo_zero : Smo (fun _ => 0) := ⟨contDiff_const, HasCompactSupport.zero⟩

theorem smo_sum {m : ℕ} {f : ℕ → ℝ → ℝ} (h : ∀ k, Smo (f k)) : Smo (fun t => ∑ k ∈ range m, f k t) := by
  induction m with
  | zero => simpa using smo_zero
  | succ m ih => simp only [sum_range_succ]; exact smo_add ih (h m)

theorem smo_aff {f : ℝ → ℝ} (hf : Smo f) {a : ℝ} (ha : a ≠ 0) (b : ℝ) : Smo (fun t => f (a * t - b)) := by
  refine ⟨hf.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const), ?_⟩
  exact hf.2.comp_homeomorph ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.subRight b))

theorem tsrc_test {φ ψ : ℝ → ℝ} (hφ : Smo φ) (hψ : Smo ψ) : IsTest (tsrc φ ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => contDiff_const.mul ?_
    exact ((hφ.1.comp (contDiff_apply ℝ ℝ (2 : Fin 3))).mul (hψ.1.comp (contDiff_apply ℝ ℝ (0 : Fin 3)))).mul (hψ.1.comp (contDiff_apply ℝ ℝ (1 : Fin 3)))
  · refine HasCompactSupport.intro (K := Set.pi Set.univ fun i : Fin 3 => if i = 2 then tsupport φ else tsupport ψ) ?_ ?_
    · refine isCompact_univ_pi fun i => ?_
      split_ifs
      · exact hφ.2
      · exact hψ.2
    · intro x hx
      have h : φ (x 2) * ψ (x 0) * ψ (x 1) = 0 := by
        by_contra hne
        refine hx fun i _ => ?_
        have h1 : φ (x 2) ≠ 0 := fun h => hne (by rw [h]; ring)
        have h2 : ψ (x 0) ≠ 0 := fun h => hne (by rw [h]; ring)
        have h3 : ψ (x 1) ≠ 0 := fun h => hne (by rw [h]; ring)
        fin_cases i
        · exact subset_tsupport _ h2
        · exact subset_tsupport _ h3
        · exact subset_tsupport _ h1
      funext i k
      show _ * (φ (x 2) * ψ (x 0) * ψ (x 1)) = 0
      rw [h, mul_zero]
  · intro x i k
    fin_cases i <;> fin_cases k <;> simp [tsrc]

theorem tsrc_supp (φ ψ : ℝ → ℝ) : tsupport (tsrc φ ψ) ⊆ {x | x 2 ∈ tsupport φ} := by
  refine closure_minimal ?_ ((isClosed_tsupport φ).preimage (continuous_apply (2 : Fin 3)))
  intro x hx
  by_contra h
  refine hx ?_
  have h1 : φ (x 2) = 0 := image_eq_zero_of_notMem_tsupport h
  funext i k
  show _ * (φ (x 2) * ψ (x 0) * ψ (x 1)) = 0
  rw [h1]; ring

theorem tsrc_add (φ₁ φ₂ ψ : ℝ → ℝ) : tsrc (fun t => φ₁ t + φ₂ t) ψ = tsrc φ₁ ψ + tsrc φ₂ ψ := by
  funext x i k; simp only [tsrc, Pi.add_apply]; ring

theorem tsrc_neg (φ ψ : ℝ → ℝ) : tsrc (fun t => -1 * φ t) ψ = -tsrc φ ψ := by
  funext x i k; simp only [tsrc, Pi.neg_apply]; ring

theorem tsrc_zero (ψ : ℝ → ℝ) : tsrc (fun _ => 0) ψ = 0 := by
  funext x i k; simp [tsrc]

/-! ## independence of sources before and after a time plane -/

theorem theta_theta (f : Source) : θ (θ f) = f := by
  funext x i k
  have h : timeRefl (timeRefl x) = x := by
    funext l; simp only [timeRefl, sgn]; split_ifs <;> ring
  simp only [θ, h, sgn]
  split_ifs <;> ring

theorem theta_neg (f : Source) : θ (-f) = -θ f := by
  funext x i k; simp [θ]

/-- the truncated functions vanish. -/
def Triv (Z : Source → ℂ) : Prop := ∀ a : Elt, a.IsPos → Sform Z a a = Sbar Z a * Sval Z a

theorem pol {Z : Source → ℂ} (hno : Triv Z) {f₁ f₂ : Source} (h₁ : IsTest f₁) (h₂ : IsTest f₂) (p₁ : PositiveTime f₁) (p₂ : PositiveTime f₂) :
    Z (f₂ - θ f₁) = Z (-θ f₁) * Z f₂ := by
  have key : ∀ c : ℂ, (Z (f₁ - θ f₁) - Z (-θ f₁) * Z f₁) + c * (Z (f₂ - θ f₁) - Z (-θ f₁) * Z f₂) +
      star c * (Z (f₁ - θ f₂) - Z (-θ f₂) * Z f₁) + star c * c * (Z (f₂ - θ f₂) - Z (-θ f₂) * Z f₂) = 0 := by
    intro c
    have h := hno ⟨2, ![1, c], ![f₁, f₂]⟩ (by
      intro i
      fin_cases i
      · exact ⟨h₁, p₁⟩
      · exact ⟨h₂, p₂⟩)
    simp only [Sform, Sbar, Sval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one] at h
    linear_combination h
  have a1 := key 1
  have a2 := key (-1)
  have a3 := key Complex.I
  simp only [star_one, star_neg, Complex.star_def, Complex.conj_I] at a1 a2 a3
  have hI := Complex.I_mul_I
  linear_combination (1 / 4 + Complex.I / 4) * a1 + (-1 / 4 + Complex.I / 4) * a2 - Complex.I / 2 * a3 +
    (1 / 2 * (Z (f₂ - θ f₁) - Z (-θ f₁) * Z f₂) - 1 / 2 * (Z (f₁ - θ f₂) - Z (-θ f₂) * Z f₁) - Complex.I / 2 * (Z (f₂ - θ f₂) - Z (-θ f₂) * Z f₂)) * hI

theorem shift_supp (t : ℝ) (f : Source) : tsupport (shift t f) ⊆ {x | x - t • (Pi.single 2 1 : R3) ∈ tsupport f} := by
  refine closure_minimal ?_ ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
  intro x hx
  exact subset_tsupport _ hx

theorem theta_supp (f : Source) : tsupport (θ f) ⊆ {x | timeRefl x ∈ tsupport f} := by
  refine closure_minimal ?_ ((isClosed_tsupport f).preimage contDiff_timeRefl_B.continuous)
  intro x hx
  refine subset_tsupport _ fun h => hx ?_
  funext i k
  simp [θ, h]

theorem fac {Z : Source → ℂ} (hno : Triv Z) (hT : TimeInvariant Z) {f g : Source} (hf : IsTest f) (hg : IsTest g) (a : ℝ)
    (sf : ∀ x ∈ tsupport f, x 2 < a) (sg : ∀ x ∈ tsupport g, a < x 2) : Z (f + g) = Z f * Z g := by
  have e2 : ∀ (t : ℝ) (x : R3), (x - t • (Pi.single 2 1 : R3)) 2 = x 2 - t := by intro t x; simp
  have hf' := isTest_shift_B (-a) f hf
  have hg' := isTest_shift_B (-a) g hg
  have pg : PositiveTime (shift (-a) g) := by
    intro x hx
    have h := sg _ (shift_supp _ _ hx)
    rw [e2] at h
    show 0 < x 2
    linarith
  have pf : PositiveTime (-θ (shift (-a) f)) := by
    intro x hx
    have h0 : x ∈ tsupport (θ (shift (-a) f)) := by
      have : tsupport (-θ (shift (-a) f)) = tsupport (θ (shift (-a) f)) := by
        unfold tsupport; rw [Function.support_neg]
      rwa [this] at hx
    have h := sf _ (shift_supp _ _ (theta_supp _ h0))
    rw [e2] at h
    have h3 : timeRefl x 2 = -x 2 := by simp [timeRefl, sgn]
    rw [h3] at h
    show 0 < x 2
    linarith
  have h := pol hno (isTest_neg_A (isTest_theta_B _ hf')) hg' pf pg
  rw [theta_neg, theta_theta, sub_neg_eq_add, neg_neg] at h
  have h4 : shift (-a) g + shift (-a) f = shift (-a) (f + g) := by
    funext x i k; simp only [shift, Pi.add_apply]; ring
  rw [h4, hT _ _ (isTest_add_B hf hg), hT _ _ hf, hT _ _ hg] at h
  exact h

/-! ## bounds pass to the limit -/

theorem pass [LamR] {δ₀ ℓ : ℝ} {j N₀ : ℕ} {δm : ℕ → ℕ → ℝ} {Zlev : ℕ → Source → ℂ} (H : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N))
    {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z) (h : ℂ × ℂ → ℝ) (hc : Continuous h) (B : ℝ) {f g : Source} (hf : IsTest f) (hg : IsTest g)
    (hE : Evl j fun N n => h (Zbox δ₀ ℓ (δm N n) N n f, Zbox δ₀ ℓ (δm N n) N n g) ≤ B) : h (Z f, Z g) ≤ B := by
  obtain ⟨N₁, hE⟩ := hE
  obtain ⟨Nk, hm, hl, -, -⟩ := hZ
  have hlev : ∀ N, N₀ ≤ N → N₁ ≤ N → h (Zlev N f, Zlev N g) ≤ B := by
    intro N h0 h1
    obtain ⟨n₁, hn⟩ := hE N h1
    obtain ⟨nk, hnk, hadm, hlk⟩ := H N h0
    refine le_of_tendsto ((hc.tendsto _).comp ((hlk f hf).prodMk_nhds (hlk g hg))) ?_
    filter_upwards [hnk.eventually_ge_atTop n₁] with k hk
    exact hn _ hk (hadm k)
  refine le_of_tendsto ((hc.tendsto _).comp ((hl f hf).prodMk_nhds (hl g hg))) ?_
  filter_upwards [hm.tendsto_atTop.eventually_ge_atTop N₀, hm.tendsto_atTop.eventually_ge_atTop N₁] with k hk hk'
  exact hlev _ hk hk'

theorem Zbox_neg [LamR] (δ₀ ℓ δm : ℝ) (hδ : 0 < δ₀) (N n : ℕ) (f : Source) : Zbox δ₀ ℓ δm N n (-f) = star (Zbox δ₀ ℓ δm N n f) := by
  by_cases hn : n = 0
  · subst hn; simp [Zbox]
  · haveI : NeZero n := ⟨hn⟩
    rw [(R2.Zbox_mean δ₀ ℓ δm hδ N n f).2.2, (R2.Zbox_mean δ₀ ℓ δm hδ N n (-f)).2.2]
    rw [Complex.star_def, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 2
    funext ω
    unfold R2.obs
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    have : ∑ p : Plaq n, (-f) (centre (eps δ₀ N) p) p.2.1.1 p.2.1.2 * ω.1 p = -∑ p : Plaq n, f (centre (eps δ₀ N) p) p.2.1.1 p.2.1.2 * ω.1 p := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun p _ => ?_
      simp only [Pi.neg_apply]; ring
    rw [this]; push_cast; ring

theorem Z_neg [LamR] {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {j N₀ : ℕ} {δm : ℕ → ℕ → ℝ} {Zlev : ℕ → Source → ℂ} (H : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N))
    {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z) {f : Source} (hf : IsTest f) : ‖Z (-f)‖ = ‖Z f‖ := by
  have h := pass H hZ (fun q => ‖q.1 - star q.2‖) (by fun_prop) 0 (isTest_neg_A hf) hf ⟨0, fun N _ => ⟨0, fun n _ _ => by
    show ‖_ - _‖ ≤ 0
    rw [Zbox_neg _ _ _ hδ, sub_self, norm_zero]⟩⟩
  have h1 : Z (-f) = star (Z f) := sub_eq_zero.1 (norm_le_zero_iff.1 h)
  rw [h1, norm_star]

/-! ## the thin plateaus -/

/-- the plateau `χ`, shrunk by the factor `n`, in the slab number `k`. -/
def thin (χ : ℝ → ℝ) (n : ℕ) (δ : ℝ) (k : ℕ) (t : ℝ) : ℝ := χ ((n : ℝ) * t - k * δ)

theorem thin_smo {χ : ℝ → ℝ} (h : Smo χ) {n : ℕ} (hn : 0 < n) (δ : ℝ) (k : ℕ) : Smo (thin χ n δ k) :=
  smo_aff h (by exact_mod_cast hn.ne') _

theorem thin_supp {χ : ℝ → ℝ} {δ : ℝ} (n k : ℕ) {t : ℝ} (ht : t ∈ tsupport (thin χ n δ k)) : (n : ℝ) * t - k * δ ∈ tsupport χ := by
  have h : tsupport (thin χ n δ k) ⊆ {t | (n : ℝ) * t - k * δ ∈ tsupport χ} := by
    refine closure_minimal ?_ ((isClosed_tsupport χ).preimage (by fun_prop))
    intro x hx
    exact subset_tsupport _ hx
  exact h ht

/-- the sum of the first `m` thin plateaus with signs. -/
def sgnd (s : ℕ → ℝ) (χ : ℝ → ℝ) (n : ℕ) (δ : ℝ) (m : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range m, s k * thin χ n δ k t

theorem sgnd_smo (s : ℕ → ℝ) {χ : ℝ → ℝ} (h : Smo χ) {n : ℕ} (hn : 0 < n) (δ : ℝ) (m : ℕ) : Smo (sgnd s χ n δ m) :=
  smo_sum fun k => smo_cmul (s k) (thin_smo h hn δ k)

theorem sgnd_supp {s : ℕ → ℝ} {χ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hs : tsupport χ ⊆ Set.Ioo 0 δ) {n : ℕ} (hn : 0 < n) {m : ℕ} {t : ℝ}
    (ht : t ∈ tsupport (sgnd s χ n δ m)) : t < m * δ / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : tsupport (sgnd s χ n δ m) ⊆ ⋃ k ∈ range m, {t | (n : ℝ) * t - k * δ ∈ tsupport χ} := by
    refine closure_minimal ?_ (isClosed_biUnion_finset fun k _ => (isClosed_tsupport χ).preimage (by fun_prop))
    intro x hx
    obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero hx
    simp only [Set.mem_iUnion]
    exact ⟨k, hk, subset_tsupport _ (right_ne_zero_of_mul hne)⟩
  obtain ⟨k, hk, h2⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h ht
  have h3 := (hs h2).2
  have h4 : ((k : ℝ) + 1) ≤ m := by exact_mod_cast mem_range.1 hk
  rw [lt_div_iff₀ hn']
  nlinarith

theorem prod_step {Z : Source → ℂ} (hno : Triv Z) (hT : TimeInvariant Z) (h0 : Z 0 = 1) (hneg : ∀ f, IsTest f → ‖Z (-f)‖ = ‖Z f‖)
    {χ ψ : ℝ → ℝ} (hχ : Smo χ) (hψ : Smo ψ) {δ : ℝ} (hδ : 0 < δ) (hs : tsupport χ ⊆ Set.Ioo 0 δ) {n : ℕ} (hn : 0 < n)
    {s : ℕ → ℝ} (h1 : ∀ k, s k = 1 ∨ s k = -1) (m : ℕ) :
    ‖Z (tsrc (sgnd s χ n δ m) ψ)‖ = ∏ k ∈ range m, ‖Z (tsrc (thin χ n δ k) ψ)‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction m with
  | zero =>
    have : sgnd s χ n δ 0 = fun _ => 0 := by funext t; simp [sgnd]
    rw [this, tsrc_zero, h0]; simp
  | succ m ih =>
    have e1 : sgnd s χ n δ (m + 1) = fun t => sgnd s χ n δ m t + s m * thin χ n δ m t := by
      funext t; unfold sgnd; rw [sum_range_succ]
    have ts := tsrc_test (thin_smo hχ hn δ m) hψ
    have hsm : Smo (fun t => s m * thin χ n δ m t) := smo_cmul (s m) (thin_smo hχ hn δ m)
    rw [e1, tsrc_add, fac hno hT (tsrc_test (sgnd_smo s hχ hn δ m) hψ) (tsrc_test hsm hψ) (m * δ / n), norm_mul, ih, prod_range_succ]
    · congr 1
      rcases h1 m with h | h
      · rw [h]; simp only [one_mul]
      · rw [h, tsrc_neg]
        exact hneg _ ts
    · intro x hx
      exact sgnd_supp hδ hs hn (tsrc_supp _ _ hx)
    · intro x hx
      have h2 := tsrc_supp _ _ hx
      have h3 : x 2 ∈ tsupport (thin χ n δ m) := by
        refine closure_mono ?_ h2
        intro t ht
        exact right_ne_zero_of_mul ht
      have h4 := (hs (thin_supp n m h3)).1
      rw [div_lt_iff₀ hn']
      linarith

/-! ## the sum with the signs + is close to the plateau -/

theorem thin_zero {χ : ℝ → ℝ} {δ : ℝ} (hs : tsupport χ ⊆ Set.Ioo 0 δ) {s : ℝ} (h : ¬ (0 < s ∧ s < δ)) : χ s = 0 := by
  by_contra hne
  exact h (hs (subset_tsupport _ hne))

theorem plus_range {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (t : ℝ) :
    0 ≤ sgnd (fun _ => 1) χ n δ n t ∧ sgnd (fun _ => 1) χ n δ n t ≤ 1 := by
  constructor
  · exact sum_nonneg fun k _ => by rw [one_mul]; exact (hχ.range _).1
  · unfold sgnd
    by_cases h : ∃ k ∈ range n, thin χ n δ k t ≠ 0
    · obtain ⟨k, hk, hne⟩ := h
      rw [sum_eq_single_of_mem k hk]
      · rw [one_mul]; exact (hχ.range _).2
      · intro k' _ hkk
        rw [one_mul]
        refine thin_zero hχ.supp fun h2 => hkk ?_
        have h1 : 0 < (n : ℝ) * t - k * δ ∧ (n : ℝ) * t - k * δ < δ := by
          by_contra h3; exact hne (thin_zero hχ.supp h3)
        rcases lt_trichotomy k' k with h4 | h4 | h4
        · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h4
          nlinarith [h1.1, h1.2, h2.1, h2.2]
        · exact h4
        · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h4
          nlinarith [h1.1, h1.2, h2.1, h2.2]
    · push Not at h
      rw [sum_eq_zero fun k hk => by rw [h k hk, mul_zero]]
      exact zero_le_one

theorem plus_out {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∉ Set.Ioo 0 δ) (s : ℕ → ℝ) :
    sgnd s χ n δ n t = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine sum_eq_zero fun k hk => ?_
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [show thin χ n δ k t = 0 from thin_zero hχ.supp fun h => ht ?_, mul_zero]
  constructor
  · by_contra h0
    nlinarith [h.1, h.2, mul_nonneg hk0 hδ.le]
  · by_contra h0
    push Not at h0
    nlinarith [h.1, h.2]

theorem int_smo {f : ℝ → ℝ} (h : Smo f) : Integrable f := h.1.continuous.integrable_of_hasCompactSupport h.2

theorem int_thin {χ : ℝ → ℝ} {n : ℕ} (δ : ℝ) (k : ℕ) : ∫ t, thin χ n δ k t = (n : ℝ)⁻¹ * ∫ t, χ t := by
  unfold thin
  have h := Measure.integral_comp_mul_left (fun s => χ (s - k * δ)) (n : ℝ)
  rw [h, integral_sub_right_eq_self (fun s => χ s) (k * δ), smul_eq_mul, abs_of_nonneg (by positivity)]

theorem int_plus {χ : ℝ → ℝ} (hχ : Smo χ) {n : ℕ} (hn : 0 < n) (δ : ℝ) : ∫ t, sgnd (fun _ => 1) χ n δ n t = ∫ t, χ t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sgnd
  simp only [one_mul]
  rw [integral_finsetSum _ fun k _ => int_smo (thin_smo hχ hn δ k)]
  simp only [int_thin, sum_const, card_range, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]

theorem int_plat {χ : ℝ → ℝ} {δ ε : ℝ} (hχ : IsPlat δ ε χ) : δ - 2 * ε ≤ ∫ t, χ t := by
  have h : ∫ t, (Set.Icc ε (δ - ε)).indicator (fun _ => (1 : ℝ)) t ≤ ∫ t, χ t := by
    refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2 ?_) (int_smo hχ.smo) fun t => ?_
    · exact integrableOn_const (by simp)
    · by_cases ht : t ∈ Set.Icc ε (δ - ε)
      · rw [Set.indicator_of_mem ht, hχ.one t ht.1 ht.2]
      · rw [Set.indicator_of_notMem ht]; exact (hχ.range t).1
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc] at h
  refine le_trans ?_ h
  refine le_trans ?_ (le_max_left _ _)
  linarith

theorem plus_close {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) :
    ∫ t, (sgnd (fun _ => 1) χ n δ n t - χ t) ^ 2 ≤ 4 * ε := by
  have h1 : Integrable ((Set.Ioo 0 δ).indicator fun _ => (2 : ℝ)) := (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have s1 : Smo (sgnd (fun _ => 1) χ n δ n) := sgnd_smo _ hχ.smo hn δ n
  have i1 := int_smo s1
  have i2 := int_smo hχ.smo
  have s2 : Smo (fun t => (sgnd (fun _ => 1) χ n δ n t - χ t) ^ 2) := by
    refine ⟨(s1.1.sub hχ.smo.1).pow 2, ?_⟩
    exact (s1.2.sub hχ.smo.2).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have h2 : ∫ t, (sgnd (fun _ => 1) χ n δ n t - χ t) ^ 2 ≤ ∫ t, (((Set.Ioo 0 δ).indicator (fun _ => (2 : ℝ)) t - sgnd (fun _ => 1) χ n δ n t) - χ t) := by
    refine integral_mono (int_smo s2) ((h1.sub i1).sub i2) fun t => ?_
    show (sgnd (fun _ => 1) χ n δ n t - χ t) ^ 2 ≤ (Set.Ioo 0 δ).indicator (fun _ => (2 : ℝ)) t - sgnd (fun _ => 1) χ n δ n t - χ t
    by_cases ht : t ∈ Set.Ioo 0 δ
    · rw [Set.indicator_of_mem ht]
      obtain ⟨a1, a2⟩ := plus_range hδ hχ (n := n) t
      obtain ⟨b1, b2⟩ := hχ.range t
      nlinarith [mul_nonneg a1 b1, mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2), mul_nonneg a1 (sub_nonneg.2 a2), mul_nonneg b1 (sub_nonneg.2 b2)]
    · rw [Set.indicator_of_notMem ht, plus_out hδ hχ hn ht, thin_zero hχ.supp ht]; norm_num
  have e1 : ∫ t, (((Set.Ioo 0 δ).indicator (fun _ => (2 : ℝ)) t - sgnd (fun _ => 1) χ n δ n t) - χ t) =
      (∫ t, (Set.Ioo 0 δ).indicator (fun _ => (2 : ℝ)) t) - (∫ t, sgnd (fun _ => 1) χ n δ n t) - ∫ t, χ t := by
    rw [← integral_sub h1 i1]; exact integral_sub (h1.sub i1) i2
  rw [e1, int_plus hχ.smo hn, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo, max_eq_left (by linarith)] at h2
  have := int_plat hχ
  linarith

/-! ## the sum with alternating signs is the derivative of a small function -/

/-- the primitive of the plateau. -/
def prim (χ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, χ t

theorem prim_deriv {χ : ℝ → ℝ} (h : Smo χ) (s : ℝ) : HasDerivAt (prim χ) (χ s) s :=
  (h.1.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem prim_smooth {χ : ℝ → ℝ} (h : Smo χ) : ContDiff ℝ (⊤ : ℕ∞) (prim χ) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (prim_deriv h s).differentiableAt, ?_⟩
  have : deriv (prim χ) = χ := funext fun s => (prim_deriv h s).deriv
  rw [this]; exact h.1

theorem prim_mono {χ : ℝ → ℝ} {δ ε : ℝ} (hχ : IsPlat δ ε χ) : Monotone (prim χ) :=
  monotone_of_hasDerivAt_nonneg (fun s => prim_deriv hχ.smo s) fun s => (hχ.range s).1

theorem prim_low {χ : ℝ → ℝ} {δ ε : ℝ} (hχ : IsPlat δ ε χ) {s : ℝ} (hs : s ≤ 0) : prim χ s = 0 := by
  unfold prim
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro t ht
  rw [Set.uIcc_of_ge hs] at ht
  exact thin_zero hχ.supp fun h => absurd h.1 (not_lt.2 ht.2)

theorem prim_high {χ : ℝ → ℝ} {δ ε : ℝ} (hχ : IsPlat δ ε χ) {s : ℝ} (hs : δ ≤ s) : prim χ s = prim χ δ := by
  unfold prim
  have hc := hχ.smo.1.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ s)]
  rw [intervalIntegral.integral_congr (a := δ) (b := s) (g := fun _ => 0), intervalIntegral.integral_zero, add_zero]
  intro t ht
  rw [Set.uIcc_of_le hs] at ht
  exact thin_zero hχ.supp fun h => absurd h.2 (not_lt.2 ht.1)

theorem prim_le {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) (s : ℝ) : 0 ≤ prim χ s ∧ prim χ s ≤ δ := by
  have h0 : prim χ 0 = 0 := prim_low hχ le_rfl
  have h1 : prim χ δ ≤ δ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hχ.smo.1.continuous.intervalIntegrable 0 δ) (continuous_const.intervalIntegrable 0 δ)
      (f := χ) (g := fun _ => (1 : ℝ)) fun t _ => (hχ.range t).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
    exact h
  constructor
  · rcases le_total s 0 with h | h
    · rw [prim_low hχ h]
    · rw [← h0]; exact prim_mono hχ h
  · rcases le_total s δ with h | h
    · exact (prim_mono hχ h).trans h1
    · rw [prim_high hχ h]; exact h1

/-- an alternating sum of a decreasing sequence of numbers ≥ 0. -/
theorem alt_le (m : ℕ) : ∀ a : ℕ → ℝ, Antitone a → (∀ k, 0 ≤ a k) → 0 ≤ ∑ k ∈ range m, (-1 : ℝ) ^ k * a k ∧ ∑ k ∈ range m, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  induction m with
  | zero => intro a _ h0; simpa using h0 0
  | succ m ih =>
    intro a ha h0
    obtain ⟨h1, h2⟩ := ih (fun k => a (k + 1)) (fun i k h => ha (by omega)) fun k => h0 _
    rw [sum_range_succ']
    have e : ∑ k ∈ range m, (-1 : ℝ) ^ (k + 1) * a (k + 1) = -∑ k ∈ range m, (-1 : ℝ) ^ k * a (k + 1) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have h3 : a 1 ≤ a 0 := ha (by omega)
    simp only [zero_add] at h2
    constructor <;> simp <;> linarith

/-- the small function. -/
def small (χ : ℝ → ℝ) (n : ℕ) (δ t : ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ range n, (-1 : ℝ) ^ k * prim χ ((n : ℝ) * t - k * δ)

theorem small_deriv {χ : ℝ → ℝ} (h : Smo χ) {n : ℕ} (hn : 0 < n) (δ : ℝ) : deriv (small χ n δ) = sgnd (fun k => (-1) ^ k) χ n δ n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext t
  have h1 : ∀ k ∈ range n, HasDerivAt (fun t => (-1 : ℝ) ^ k * prim χ ((n : ℝ) * t - k * δ)) ((-1 : ℝ) ^ k * (χ ((n : ℝ) * t - k * δ) * (n : ℝ))) t := by
    intro k _
    refine HasDerivAt.const_mul _ ?_
    refine (prim_deriv h _).comp t ?_
    simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sub_const (k * δ)
  have h2 := (HasDerivAt.fun_sum h1).const_mul (n : ℝ)⁻¹
  refine h2.deriv.trans ?_
  unfold sgnd thin
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

theorem small_out {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) (he : Even n) {t : ℝ} (ht : ¬ (0 ≤ t ∧ t ≤ δ)) :
    small χ n δ t = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold small
  rw [mul_eq_zero]; right
  rcases lt_or_ge t 0 with h | h
  · refine sum_eq_zero fun k _ => ?_
    rw [prim_low hχ, mul_zero]
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith [mul_nonneg hk0 hδ.le]
  · have h2 : δ < t := by by_contra h3; exact ht ⟨h, not_lt.1 h3⟩
    have h3 : ∑ k ∈ range n, (-1 : ℝ) ^ k * prim χ ((n : ℝ) * t - k * δ) = ∑ k ∈ range n, (-1 : ℝ) ^ k * prim χ δ := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
      rw [prim_high hχ]
      nlinarith
    rw [h3, ← sum_mul, neg_one_geom_sum, ite_eq_left he, zero_mul]

theorem small_smo {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) (he : Even n) : Smo (small χ n δ) := by
  constructor
  · refine contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul ((prim_smooth hχ.smo).comp ?_))
    exact (contDiff_const.mul contDiff_id).sub contDiff_const
  · refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := δ)) fun t ht => small_out hδ hχ hn he ht

theorem small_le {χ : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hχ : IsPlat δ ε χ) {n : ℕ} (hn : 0 < n) (t : ℝ) : |small χ n δ t| ≤ δ / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := alt_le n (fun k => prim χ ((n : ℝ) * t - k * δ)) (fun i k h => prim_mono hχ (by
    have : (i : ℝ) ≤ k := by exact_mod_cast h
    nlinarith)) fun k => (prim_le hδ hχ _).1
  have h3 := h2.trans (prim_le hδ hχ _).2
  unfold small
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hn'.le) h1), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hn'.le)

/-! ## plateaus exist -/

theorem plat_exists (δ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ χ, IsPlat δ ε χ := by
  let a : ℝ → ℝ := fun t => (3 / ε) * t - 1
  let b : ℝ → ℝ := fun t => (3 / ε) * (δ - t) - 1
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := (contDiff_const.mul contDiff_id).sub contDiff_const
  have hb : ContDiff ℝ (⊤ : ℕ∞) b := (contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const
  have e3 : 3 / ε * (ε / 3) = 1 := by field_simp
  have p3 : 0 < 3 / ε := by positivity
  have hsub : ∀ t, Real.smoothTransition (a t) * Real.smoothTransition (b t) ≠ 0 → t ∈ Set.Icc (ε / 3) (δ - ε / 3) := by
    intro t ht
    constructor
    · by_contra h
      push Not at h
      refine ht ?_
      rw [Real.smoothTransition.zero_of_nonpos (x := a t), zero_mul]
      show 3 / ε * t - 1 ≤ 0
      nlinarith
    · by_contra h
      push Not at h
      refine ht ?_
      rw [Real.smoothTransition.zero_of_nonpos (x := b t), mul_zero]
      show 3 / ε * (δ - t) - 1 ≤ 0
      nlinarith
  refine ⟨fun t => Real.smoothTransition (a t) * Real.smoothTransition (b t), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ha).mul (Real.smoothTransition.contDiff.comp hb)
  · refine HasCompactSupport.intro (isCompact_Icc (a := ε / 3) (b := δ - ε / 3)) fun t ht => ?_
    by_contra h
    exact ht (hsub t h)
  · intro t
    have h1 := Real.smoothTransition.nonneg (a t)
    have h2 := Real.smoothTransition.nonneg (b t)
    have h3 := Real.smoothTransition.le_one (a t)
    have h4 := Real.smoothTransition.le_one (b t)
    exact ⟨mul_nonneg h1 h2, mul_le_one₀ h3 h2 h4⟩
  · intro t ht
    have h := closure_minimal (s := Function.support fun t => Real.smoothTransition (a t) * Real.smoothTransition (b t)) (fun t ht => hsub t ht) isClosed_Icc ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro t h1 h2
    have e4 : 3 / ε * ε = 3 := by field_simp
    have h3 : 1 ≤ a t := by show 1 ≤ 3 / ε * t - 1; nlinarith
    have h4 : 1 ≤ b t := by show 1 ≤ 3 / ε * (δ - t) - 1; nlinarith
    show Real.smoothTransition (a t) * Real.smoothTransition (b t) = 1
    rw [Real.smoothTransition.one_of_one_le h3, Real.smoothTransition.one_of_one_le h4, one_mul]

theorem plat_mono {δ ε ε' : ℝ} (h : ε ≤ ε') {χ : ℝ → ℝ} (hχ : IsPlat δ ε χ) : IsPlat δ ε' χ :=
  ⟨hχ.smo, hχ.range, hχ.supp, fun t h1 h2 => hχ.one t (h.trans h1) (by linarith)⟩

end

end LimP

open LimP in
/-- **E4.** -/
theorem limNT [LamR] : LimNT := by
  intro hC hD δ₀ hδ ℓ j hj hje δm N₀ Zlev H ψ ε₀ c₃ hψ hε₀ hc₃ hlow Z hZ
  by_contra hno
  have hno : Triv Z := by
    intro a ha
    by_contra h
    exact hno ⟨a, ha, h⟩
  obtain ⟨C₁, hC₁, hC⟩ := hC δ₀ ℓ hδ j hj hje δm ψ hψ
  obtain ⟨C₂, hC₂, hD⟩ := hD δ₀ ℓ hδ j hj hje δm δ₀ ψ hψ
  -- the plateau
  let B : ℝ := c₃ / (4 * (C₁ + 1))
  have hB : 0 < B := by positivity
  have hB1 : C₁ * B ≤ c₃ / 4 := by
    show C₁ * (c₃ / (4 * (C₁ + 1))) ≤ c₃ / 4
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let ε : ℝ := min ε₀ (B ^ 2 / 5)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  obtain ⟨χ, hχ⟩ := plat_exists δ₀ hε
  -- the number of slabs
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C₂ * δ₀ / c₃)
  let n : ℕ := 2 * (m + 1)
  have hn : 0 < n := by omega
  have hne : Even n := even_two_mul _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB2 : C₂ * (δ₀ / n) ≤ c₃ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hn' (by norm_num)]
    rw [div_lt_iff₀ hc₃] at hm
    have : (n : ℝ) = 2 * (m + 1) := by push_cast [n]; ring
    rw [this]
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  have hT : TimeInvariant Z := by obtain ⟨_, _, _, h, _⟩ := hZ; exact h
  have h0 := R2.continuum_zero hδ hj H hZ
  have hneg : ∀ f, IsTest f → ‖Z (-f)‖ = ‖Z f‖ := fun f hf => Z_neg hδ H hZ hf
  have p1 := prod_step hno hT h0 hneg hχ.smo hψ hδ hχ.supp hn (s := fun _ => 1) (fun _ => Or.inl rfl) n
  have p2 := prod_step hno hT h0 hneg hχ.smo hψ hδ hχ.supp hn (s := fun k => (-1) ^ k) (fun k => neg_one_pow_eq_or ℝ k) n
  rw [← p1] at p2
  have s1 := sgnd_smo (fun _ => 1) hχ.smo hn δ₀ n
  have s2 := sgnd_smo (fun k => (-1) ^ k) hχ.smo hn δ₀ n
  have t0 := tsrc_test hχ.smo hψ
  -- the three bounds
  have b1 : ‖Z (tsrc χ ψ)‖ ≤ 1 - c₃ := pass H hZ (fun q => ‖q.1‖) (by fun_prop) _ t0 t0 (hlow χ (plat_mono (min_le_left _ _) hχ))
  have b2 : ‖Z (tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ) - Z (tsrc χ ψ)‖ ≤ C₁ * B := by
    refine pass H hZ (fun q => ‖q.1 - q.2‖) (by fun_prop) _ (tsrc_test s1 hψ) t0 (hC _ _ s1 hχ.smo B hB ?_)
    have h1 := plus_close hδ hχ hn
    have h2 : ε ≤ B ^ 2 / 5 := min_le_right _ _
    have h3 : 0 < B ^ 2 := by positivity
    linarith
  have b3 : ‖Z (tsrc (sgnd (fun k => (-1) ^ k) χ n δ₀ n) ψ) - 1‖ ≤ C₂ * (δ₀ / n) := by
    refine pass H hZ (fun q => ‖q.1 - 1‖) (by fun_prop) _ (tsrc_test s2 hψ) (tsrc_test s2 hψ) ?_
    have h := hD (small χ n δ₀) (small_smo hδ hχ hn hne) (fun t ht => by
      by_contra h; exact ht (small_out hδ hχ hn hne h)) (δ₀ / n) (by positivity) (small_le hδ hχ hn)
    rw [small_deriv hχ.smo hn] at h
    exact h
  have t1 := norm_sub_norm_le (Z (tsrc (sgnd (fun _ => 1) χ n δ₀ n) ψ)) (Z (tsrc χ ψ))
  have t2 := norm_sub_norm_le (1 : ℂ) (Z (tsrc (sgnd (fun k => (-1) ^ k) χ n δ₀ n) ψ))
  rw [norm_one, norm_sub_rev] at t2
  linarith

end PaperLean

#print axioms PaperLean.limNT
