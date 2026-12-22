import PaperTayg
import PaperNetProof
import PaperEngProof
import PaperMinProof

/-!
# Proofs of `SteinerRed`, `TayL`, `StepTay`

The statements are those of the modules `PaperTay` and `PaperTayg`.
* `steinerRed`: a network contains a rooted tree on everything that is reached from `q` (`TaP.ex_tree`, `TaP.tree_len`); among the rooted trees with the end points and a length of at most `netp` take one with the least number of vertices; there every
  vertex that is no end point has two children (`TaP.two_children`); count the children.
* `tayL`: the displaced family over the product of the system with the discs is given by F3; by uniqueness it is `solv` of the displaced data; its value at the discs gives the norm (`Loc.bd`) and all hypotheses of the holomorphy (`MinHol`, `Loc.hol`) at the points of the ball; then the
  Taylor coefficients with one choice of functions for all fine sites (`TaP.taylorNBx`).
* `stepTay`: `tayL` at the height `h+1` for the labels of a step, with the network weights of the fine lattice (`TaP.lbW`); the displacements are read by few labels nearby (`TaP.lab_NB`, `TaP.extB_NB`, `TaP.dbd_step`); the reduced network is projected to the lattice of the height `h+1` (`TaP.net_prj`, `TaP.lbW_low`).
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-! ## rooted trees -/

/-- a rooted tree on the vertices `A`: the root `q`, the parents `p`, a rank `r` that decreases from a vertex to its parent. -/
structure TaP.RT {Q : Type} (q : Q) (A : Finset Q) (p : Q → Q) (r : Q → ℕ) : Prop where
  root : q ∈ A
  par : ∀ a ∈ A, a ≠ q → p a ∈ A
  rk : ∀ a ∈ A, a ≠ q → r (p a) < r a

namespace TaP

variable {Q I : Type} {d : Q → Q → ℕ} {q : Q} {A : Finset Q} {p : Q → Q} {r : Q → ℕ}

/-- a network contains a rooted tree on everything that is reached from `q`. -/
theorem ex_tree (G : Finset (Q × Q)) (hfin : Fintype Q) (q : Q) : ∃ (A : Finset Q) (p : Q → Q) (r : Q → ℕ), RT q A p r ∧ (∀ a ∈ A, a ≠ q → (a, p a) ∈ G ∨ (p a, a) ∈ G) ∧ ∀ z, NmP.Conn G q z → z ∈ A := by
  let P : Finset Q → Prop := fun A => ∃ (p : Q → Q) (r : Q → ℕ), RT q A p r ∧ ∀ a ∈ A, a ≠ q → (a, p a) ∈ G ∨ (p a, a) ∈ G
  have h0 : ((univ : Finset (Finset Q)).filter P).Nonempty := ⟨{q}, Finset.mem_filter.2 ⟨Finset.mem_univ _, id, fun _ => 0,
    ⟨Finset.mem_singleton_self q, fun a ha h => absurd (Finset.mem_singleton.1 ha) h, fun a ha h => absurd (Finset.mem_singleton.1 ha) h⟩, fun a ha h => absurd (Finset.mem_singleton.1 ha) h⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image _ Finset.card h0
  obtain ⟨-, p, r, hT, hG⟩ := Finset.mem_filter.1 hA
  refine ⟨A, p, r, hT, hG, fun z hz => ?_⟩
  induction hz with
  | refl => exact hT.root
  | @tail b c _ hbc ih =>
    by_contra hc
    have hcq : c ≠ q := fun h => hc (h ▸ hT.root)
    have hne : ∀ a ∈ A, a ≠ c := fun a ha h => hc (h ▸ ha)
    have h1 : P (insert c A) := by
      refine ⟨Function.update p c b, Function.update r c (r b + 1), ⟨Finset.mem_insert_of_mem hT.root, fun a ha haq => ?_, fun a ha haq => ?_⟩, fun a ha haq => ?_⟩
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · rw [Function.update_self]; exact Finset.mem_insert_of_mem ih
        · rw [Function.update_of_ne (hne a ha)]; exact Finset.mem_insert_of_mem (hT.par a ha haq)
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · rw [Function.update_self, Function.update_self, Function.update_of_ne (hne b ih)]; exact Nat.lt_succ_self _
        · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne a ha), Function.update_of_ne (hne _ (hT.par a ha haq))]; exact hT.rk a ha haq
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · rw [Function.update_self]; exact hbc.symm
        · rw [Function.update_of_ne (hne a ha)]; exact hG a ha haq
    have h2 := hmax (insert c A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    rw [Finset.card_insert_of_notMem hc] at h2
    omega

/-- the edges of the tree are different edges of the network. -/
theorem tree_len (hs : ∀ x y, d x y = d y x) {G : Finset (Q × Q)} (hT : RT q A p r) (hG : ∀ a ∈ A, a ≠ q → (a, p a) ∈ G ∨ (p a, a) ∈ G) : ∑ a ∈ A.erase q, d a (p a) ≤ ∑ e ∈ G, d e.1 e.2 := by
  let f : Q → Q × Q := fun a => if (a, p a) ∈ G then (a, p a) else (p a, a)
  have h1 : ∀ a, d (f a).1 (f a).2 = d a (p a) := fun a => by
    show d (if (a, p a) ∈ G then (a, p a) else (p a, a)).1 (if (a, p a) ∈ G then (a, p a) else (p a, a)).2 = _
    split_ifs
    · rfl
    · exact hs _ _
  have hor : ∀ a, f a = (a, p a) ∨ f a = (p a, a) := fun a => by
    show (if (a, p a) ∈ G then (a, p a) else (p a, a)) = _ ∨ (if (a, p a) ∈ G then (a, p a) else (p a, a)) = _
    split_ifs <;> simp
  have hinj : Set.InjOn f (A.erase q : Finset Q) := by
    intro a ha b hb hab
    have ha' := Finset.mem_erase.1 (Finset.mem_coe.1 ha); have hb' := Finset.mem_erase.1 (Finset.mem_coe.1 hb)
    have r1 := hT.rk a ha'.2 ha'.1; have r2 := hT.rk b hb'.2 hb'.1
    rcases hor a with e1 | e1 <;> rcases hor b with e2 | e2 <;> rw [e1, e2] at hab <;> have e3 := congrArg Prod.fst hab <;> have e4 := congrArg Prod.snd hab <;> simp only at e3 e4
    · exact e3
    · rw [← e3] at r2; rw [e4] at r1; omega
    · rw [← e4] at r2; rw [e3] at r1; omega
    · exact e4
  have h2 : ∑ a ∈ A.erase q, d a (p a) = ∑ e ∈ (A.erase q).image f, d e.1 e.2 := by
    rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun a _ => (h1 a).symm
  rw [h2]
  refine Finset.sum_le_sum_of_subset fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  have ha' := Finset.mem_erase.1 ha
  show (if (a, p a) ∈ G then (a, p a) else (p a, a)) ∈ G
  split_ifs with h
  · exact h
  · exact (hG a ha'.2 ha'.1).resolve_left h

/-- in a rooted tree with the least number of vertices, a vertex that is no end point has two children. -/
theorem two_children (htri : ∀ x y z, d x z ≤ d x y + d y z) {T : Finset Q} {n : ℕ} (hT : RT q A p r) (hTA : T ⊆ A) (hn : ∑ a ∈ A.erase q, d a (p a) ≤ n)
    (hmin : ∀ (A' : Finset Q) (p' : Q → Q) (r' : Q → ℕ), RT q A' p' r' → T ⊆ A' → ∑ a ∈ A'.erase q, d a (p' a) ≤ n → A.card ≤ A'.card) (a : Q) (ha : a ∈ A) (haq : a ≠ q) (haT : a ∉ T) :
    2 ≤ ((A.erase q).filter fun c => p c = a).card := by
  by_contra hlt
  have hcard : (A.erase a).card < A.card := Finset.card_erase_lt_of_mem ha
  have hTA' : T ⊆ A.erase a := fun t ht => Finset.mem_erase.2 ⟨fun h => haT (h ▸ ht), hTA ht⟩
  have hq' : q ∈ A.erase a := Finset.mem_erase.2 ⟨haq.symm, hT.root⟩
  have hpa : p a ≠ a := fun h => by have := hT.rk a ha haq; rw [h] at this; exact lt_irrefl _ this
  have hsum : ∑ b ∈ A.erase q, d b (p b) = d a (p a) + ∑ b ∈ (A.erase a).erase q, d b (p b) := by
    rw [Finset.erase_right_comm]; exact (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨haq, ha⟩)).symm
  rcases Nat.lt_or_ge ((A.erase q).filter fun c => p c = a).card 1 with h0 | h1
  · -- no child: remove the vertex
    have h0' := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h0)
    have hno : ∀ c ∈ A, c ≠ q → p c ≠ a := fun c hc hcq h => by
      have : c ∈ (A.erase q).filter fun c => p c = a := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hcq, hc⟩, h⟩
      rw [h0'] at this; exact absurd this (Finset.notMem_empty c)
    have := hmin (A.erase a) p r ⟨hq', fun b hb hbq => Finset.mem_erase.2 ⟨hno b (Finset.mem_of_mem_erase hb) hbq, hT.par b (Finset.mem_of_mem_erase hb) hbq⟩,
      fun b hb hbq => hT.rk b (Finset.mem_of_mem_erase hb) hbq⟩ hTA' (by omega)
    omega
  · -- one child: join it to the parent
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (by omega : ((A.erase q).filter fun c => p c = a).card = 1)
    have hc' : c ∈ (A.erase q).filter fun c => p c = a := hc ▸ Finset.mem_singleton_self c
    obtain ⟨hc1, hpc⟩ := Finset.mem_filter.1 hc'
    obtain ⟨hcq, hcA⟩ := Finset.mem_erase.1 hc1
    have huniq : ∀ b ∈ A, b ≠ q → p b = a → b = c := fun b hb hbq h => Finset.mem_singleton.1 (hc ▸ Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hbq, hb⟩, h⟩)
    have hca : c ≠ a := fun h => by have := hT.rk c hcA hcq; rw [hpc, h] at this; exact lt_irrefl _ this
    have hcm : c ∈ (A.erase a).erase q := Finset.mem_erase.2 ⟨hcq, Finset.mem_erase.2 ⟨hca, hcA⟩⟩
    have hT' : RT q (A.erase a) (Function.update p c (p a)) r := by
      refine ⟨hq', fun b hb hbq => ?_, fun b hb hbq => ?_⟩
      · by_cases hbc : b = c
        · subst hbc; rw [Function.update_self]; exact Finset.mem_erase.2 ⟨hpa, hT.par a ha haq⟩
        · rw [Function.update_of_ne hbc]
          exact Finset.mem_erase.2 ⟨fun h => hbc (huniq b (Finset.mem_of_mem_erase hb) hbq h), hT.par b (Finset.mem_of_mem_erase hb) hbq⟩
      · by_cases hbc : b = c
        · subst hbc; rw [Function.update_self]
          have h1 := hT.rk a ha haq; have h2 := hT.rk b hcA hcq; rw [hpc] at h2; omega
        · rw [Function.update_of_ne hbc]; exact hT.rk b (Finset.mem_of_mem_erase hb) hbq
    have hs1 : ∑ b ∈ (A.erase a).erase q, d b (p b) = d c a + ∑ b ∈ ((A.erase a).erase q).erase c, d b (p b) := by
      rw [← Finset.add_sum_erase _ _ hcm, hpc]
    have hs2 : ∑ b ∈ (A.erase a).erase q, d b (Function.update p c (p a) b) = d c (p a) + ∑ b ∈ ((A.erase a).erase q).erase c, d b (p b) := by
      rw [← Finset.add_sum_erase _ _ hcm, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    have h3 := htri c a (p a)
    have := hmin (A.erase a) _ r hT' hTA' (by omega)
    omega

/-- all vertices are reached from the root. -/
theorem tree_conn (hT : RT q A p r) : ∀ (n : ℕ) (a : Q), a ∈ A → r a ≤ n → NmP.Conn ((A.erase q).image fun a => (a, p a)) q a := by
  intro n
  induction n with
  | zero =>
    intro a ha h
    by_cases haq : a = q
    · subst haq; exact Relation.ReflTransGen.refl
    · have := hT.rk a ha haq; omega
  | succ n ih =>
    intro a ha h
    by_cases haq : a = q
    · subst haq; exact Relation.ReflTransGen.refl
    · have h1 := hT.rk a ha haq
      exact (ih (p a) (hT.par a ha haq) (by omega)).tail (Or.inr (Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨haq, ha⟩, rfl⟩))

end TaP

open TaP in
/-- **the reduction of a network.** -/
theorem steinerRed : SteinerRed := by
  intro Q I _ d pl hQ hne q S
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) hne q S
  have h2' : ∀ i, ∃ z, i ∈ S → z ∈ pl i ∧ NmP.Conn G q z := fun i => by
    by_cases hi : i ∈ S
    · obtain ⟨z, hz, h⟩ := h2 i hi; exact ⟨z, fun _ => ⟨hz, h⟩⟩
    · exact ⟨q, fun h => absurd h hi⟩
  choose z hz using h2'
  obtain ⟨A₀, p₀, r₀, hT₀, hG₀, hc₀⟩ := ex_tree G inferInstance q
  let P : ℕ → Prop := fun n => ∃ (A : Finset Q) (p : Q → Q) (r : Q → ℕ), RT q A p r ∧ S.image z ⊆ A ∧ ∑ a ∈ A.erase q, d a (p a) ≤ netp d pl q S ∧ A.card = n
  have hP : ∃ n, P n := ⟨A₀.card, A₀, p₀, r₀, hT₀, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact hc₀ _ (hz i hi).2, h1 ▸ tree_len hQ.symm hT₀ hG₀, rfl⟩
  obtain ⟨A, p, r, hT, hTA, hlen, hcard⟩ := Nat.find_spec hP
  have hmin : ∀ (A' : Finset Q) (p' : Q → Q) (r' : Q → ℕ), RT q A' p' r' → S.image z ⊆ A' → ∑ a ∈ A'.erase q, d a (p' a) ≤ netp d pl q S → A.card ≤ A'.card := fun A' p' r' h h' h'' => by
    rw [hcard]; exact Nat.find_min' hP ⟨A', p', r', h, h', h'', rfl⟩
  have hch := two_children hQ.tri hT hTA hlen hmin
  have herase : (A.erase q).card + 1 = A.card := Finset.card_erase_add_one hT.root
  -- the number of edges, vertex by vertex
  have hcount : (A.erase q).card = ∑ a ∈ A, ((A.erase q).filter fun c => p c = a).card :=
    Finset.card_eq_sum_card_fiberwise fun c hc => hT.par c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
  set E : Finset Q := insert q (S.image z) with hE
  have hE1 : E.card ≤ S.card + 1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hE2 : E ⊆ A := Finset.insert_subset hT.root hTA
  have hlow : 2 * (A \ E).card ≤ (A.erase q).card := by
    rw [hcount, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum (g := fun a => ((A.erase q).filter fun c => p c = a).card) fun a ha => ?_).trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
    exact hch a ha1 (fun h => ha2 (h ▸ Finset.mem_insert_self _ _)) fun h => ha2 (Finset.mem_insert_of_mem h)
  have hsplit : (A \ E).card + E.card = A.card := Finset.card_sdiff_add_card_eq_card hE2
  refine ⟨(A.erase q).image fun a => (a, p a), A, hT.root, fun i hi => ⟨z i, (hz i hi).1, hTA (Finset.mem_image_of_mem z hi)⟩, fun a ha => tree_conn hT _ a ha le_rfl, ?_, ?_, by omega⟩
  · rw [Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]; exact hlen
  · exact Finset.card_image_le.trans (by omega)


namespace TaP

/-! ## norms: substitutions, numbers -/

/-- a substitution that acts on every parameter separately keeps the norms. -/
theorem NB_sub {Q : Type} {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (φ : ∀ i, s.D i → s.D i) : s.NB q (fun ω => F fun i => φ i (ω i)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  exact ⟨fun T ω => f T fun i => φ i (ω i), b, fun T => ⟨(h1 T).1, fun ω ω' hω => (h1 T).2 _ _ fun i hi => by rw [hω i hi]⟩, fun T ω => h2 T _, fun ω => h3 _, h4⟩

theorem lip_mono {Q : Type} {s : Sys Q} {d : Q → Q → ℕ} {γ γ' : ℝ} (h : s.Lip d 1 γ) (hγ : γ ≤ γ') : s.Lip d 1 γ' := fun q q' T => by
  refine (h q q' T).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (s.one_le _ _)))
  rw [one_mul, one_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))

/-- Taylor coefficients with one choice of functions for all cubes. -/
theorem taylorNBx {Q L : Type} [Fintype L] (s : Sys Q) (w : Wts Q L) (R R' B : ℝ) (hR : 0 < R') (hRR : R' < R) (F : (L → ℂ) → s.Om → ℂ) (hF : ∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R))
    (q₀ : Q) (hB₀ : (s.prod w.discs).NB q₀ (fun ω => F (discV w R' ω) (fstO ω)) B) :
    ∃ c : (L → ℕ) → s.Om → ℂ, (∀ ω, c (fun _ => 0) ω = F 0 ω) ∧
      (∀ q, (s.prod w.discs).NB q (fun ω => F (discV w R' ω) (fstO ω)) B → ∀ α, s.NB q (c α) (2 ^ (univ.filter fun u => α u ≠ 0).card * B / (R' ^ (∑ u, α u) * w.wt q (univ.filter fun u => α u ≠ 0)))) ∧
      ∀ y : L → ℂ, (∀ u, ‖y u‖ < R') → ∀ ω, HasSum (fun α : L → ℕ => c α ω * ∏ u, y u ^ α u) (F y ω) := by
  have hsum : ∀ y : L → ℂ, (∀ u, ‖y u‖ < R') → ∀ ω, HasSum (fun α : L → ℕ => NeP.cf (fun y => F y ω) R' α * ∏ u, y u ^ α u) (F y ω) := fun y hy ω =>
    NeP.cf_hasSum (hF ω) hR hRR (NeP.torus_norm hB₀ ω) hy
  refine ⟨fun α ω => NeP.cf (fun y => F y ω) R' α, fun ω => ?_, fun q hB α => ?_, hsum⟩
  · have h1 := hsum 0 (fun u => by rw [Pi.zero_apply, norm_zero]; exact hR) ω
    have h2 := hasSum_single (f := fun α : L → ℕ => NeP.cf (fun y => F y ω) R' α * ∏ u, (0 : L → ℂ) u ^ α u) (fun _ => 0) fun α hα => by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hα
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [Pi.zero_apply, zero_pow hu]), mul_zero]
    have h3 := h2.unique h1
    simpa using h3
  · set S : Finset L := univ.filter fun u => α u ≠ 0 with hS
    have hw : 0 < w.wt q S := zero_lt_one.trans_le (w.one_le q S)
    have h1 := NeP.avL_NB (s := s) (q := q) (univ : Finset L).toList (F := fun θ ω => (∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) ω) * NeP.mono R' α θ)
      (B := 2 ^ S.card * B / (R' ^ (∑ u, α u) * w.wt q S)) (fun ω => (continuous_finsetSum _ fun S' _ => continuous_const.mul (NeP.pt_cont (hF ω) hR hRR _)).mul (NeP.mono_cont hR α)) (fun θ => by
        refine (((NeP.torus_mixed hB S θ).const_mul (NeP.mono R' α θ)).congr fun ω => mul_comm _ _).mono (le_of_eq ?_)
        rw [NeP.mono_norm hR]
        field_simp) 0
    refine h1.congr fun ω => ?_
    exact NeP.cf_alt (hF ω) hR hRR α S fun u hu => (Finset.mem_filter.1 hu).2

/-! ## configurations -/

section
variable {M N i : ℕ} {s : Sys (Si (side M N))}

theorem nb_pt {Q : Type} (q : Q) {c : ℂ} {B : ℝ} (h : ‖c‖ ≤ B) : (SysPt Q).NB q (fun _ => c) B := (Sys.NB.const q c).mono h

/-- the values of a family have the bounds of the family. -/
theorem fbd_pt {F : s.Om → FF M N} {c : ℝ} (H : FBd N i s F c) (ω : s.Om) : FBd N i (SysPt _) (fun _ => F ω) c where
  ψ_le x := nb_pt _ ((H.ψ_le x).norm_le ω)
  ψ'_le x := nb_pt _ ((H.ψ'_le x).norm_le ω)
  dψ_le b := nb_pt _ ((H.dψ_le b).norm_le ω)
  dψ'_le b := nb_pt _ ((H.dψ'_le b).norm_le ω)
  α_le b := nb_pt _ ((H.α_le b).norm_le ω)
  dα_le b ν := nb_pt _ ((H.dα_le b ν).norm_le ω)

theorem fbd_fst {s' : Sys (Si (side M N))} {F : s.Om → FF M N} {c : ℝ} (H : FBd N i s F c) : FBd N i (s.prod s') (fun ω => F (fstO ω)) c where
  ψ_le x := NeP.fst_NB (H.ψ_le x)
  ψ'_le x := NeP.fst_NB (H.ψ'_le x)
  dψ_le b := NeP.fst_NB (H.dψ_le b)
  dψ'_le b := NeP.fst_NB (H.dψ'_le b)
  α_le b := NeP.fst_NB (H.α_le b)
  dα_le b ν := NeP.fst_NB (H.dα_le b ν)

theorem dbd_snd {s' : Sys (Si (side M N))} {ζ ζ' : s'.Om → Sc M i} {a : s'.Om → Bf M i} {c : ℝ} (H : DBd N i s' ζ ζ' a c) : DBd N i (s.prod s') (fun ω => ζ (sndO ω)) (fun ω => ζ' (sndO ω)) (fun ω => a (sndO ω)) c where
  ζ_le x := NeP.snd_NB (H.ζ_le x)
  ζ'_le x := NeP.snd_NB (H.ζ'_le x)
  a_le x μ := NeP.snd_NB (H.a_le x μ)

/-- `solv` is the solution in the ball of uniqueness. -/
theorem solv_eq [LamR] [NeZero M] {δ Mc gM x₀ : ℝ} {k : MinC} (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) (K : GKer M N δ Mc) (hx : 0 ≤ x₀) (hx' : x₀ * 5 ^ (N - i) ≤ k.c₂) {F : FF M N} {ζ ζ' : Sc M i} {a : Bf M i}
    (hC : Crit K i x₀ F ζ ζ' a) (hB : FBd N i (SysPt _) (fun _ => F) k.c₀) : solv K i x₀ k.c₀ ζ ζ' a = F := by
  have hh : ∃ F : FF M N, Crit K i x₀ F ζ ζ' a ∧ FBd N i (SysPt _) (fun _ => F) k.c₀ := ⟨F, hC, hB⟩
  unfold solv
  rw [dite_eq_left hh]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hh
  exact (hF1 M N i hM hi K x₀ hx hx').2 _ _ _ _ _ h1 hC h2 hB

end

/-- a linear function of finitely many numbers is holomorphic. -/
theorem lin_diff {L E : Type} [Fintype L] (D : (L → ℂ) →ₗ[ℂ] (E → ℂ)) (y : E) : Differentiable ℂ fun v => D v y := by
  have h := (LinearMap.toContinuousLinearMap ((LinearMap.proj y : (E → ℂ) →ₗ[ℂ] ℂ) ∘ₗ D)).differentiable
  exact h

end TaP

open TaP in
/-- **Taylor coefficients, general form.** -/
theorem tayL [LamR] : TayL := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  have hCm := k.Cm_le
  have hc1 := k.c₁_pos
  have hc2 := k.c₂_pos
  have hc0 := k.c₀_pos
  have hsm := k.small.1
  have hc20 : k.c₂ ≤ k.c₀ / 25 := le_trans (by nlinarith) hsm
  refine ⟨2 * k.Cm + k.c₂ / k.c₁, by have : 0 ≤ k.c₂ / k.c₁ := by positivity
                                     linarith, ?_⟩
  set C₁ : ℝ := 2 * k.Cm + k.c₂ / k.c₁ with hC₁
  have hq : 0 < k.c₂ / k.c₁ := by positivity
  have hC1 : 0 < C₁ := by rw [hC₁]; linarith
  intro M N i _ hiN p hpδ hpM hpc hdiv hx0 hx gf cf B f hgf hgfM hcf hcf2 hf s L _ w hs F hF hFb Dz Dz' Db R hR hD q
  subst hpδ; subst hpM
  -- numbers
  have hσ0 : 0 ≤ cf / C₁ := by positivity
  have hσ1 : cf / C₁ ≤ k.c₁ := by
    rw [div_le_iff₀ hC1]
    have : k.c₁ * (k.c₂ / k.c₁) = k.c₂ := by field_simp
    calc cf ≤ k.c₂ := hcf2
      _ = k.c₁ * (k.c₂ / k.c₁) := this.symm
      _ ≤ k.c₁ * C₁ := mul_le_mul_of_nonneg_left (by rw [hC₁]; linarith) hc1.le
  have hσ2 : k.Cm * (cf / C₁) ≤ cf / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hC1 two_pos]
    nlinarith [mul_pos hcf hq]
  have hs' : SysH N i gM (s.prod w.discs) := lip_mono hs (mul_le_mul_of_nonneg_right hgfM (by positivity))
  -- the displaced family
  have hF' : ∀ ω : (s.prod w.discs).Om, Crit p.K i p.x₀ (F (fstO ω)) ((F (fstO ω)).dat i p.x₀) ((F (fstO ω)).dat' i p.x₀) (Qb N i (F (fstO ω)).α) := fun ω => hF _
  obtain ⟨Fp, hFp, hcl, -, -⟩ := (hF3 M N i hdiv hiN p.K p.x₀ hx0 hx (s.prod w.discs) hs' (fun ω => F (fstO ω)) _ _ _ hF' (MiP.FBd.mono' (fbd_fst hFb) (by linarith))).2 _ _ _ (cf / C₁) hσ0 hσ1 (dbd_snd (s := s) hD)
  have hFpd : ∀ ω, Crit p.K i p.x₀ (Fp ω) ((F (fstO ω)).dat i p.x₀ + Dz (discV w R ω)) ((F (fstO ω)).dat' i p.x₀ + Dz' (discV w R ω)) (Qb N i (F (fstO ω)).α + Db (discV w R ω)) := hFp
  have hFpB : FBd N i (s.prod w.discs) Fp cf := MiP.FBd.mono' (MiP.FBd.addCl (fbd_fst hFb) hcl) (by linarith)
  -- the solutions as functions of the labels
  set Φ : (L → ℂ) → s.Om → FF M N := fun v ω => solv p.K i p.x₀ p.c₀ ((F ω).dat i p.x₀ + Dz v) ((F ω).dat' i p.x₀ + Dz' v) (Qb N i (F ω).α + Db v) with hΦ
  have hΦp : ∀ ω, Φ (discV w R ω) (fstO ω) = Fp ω := fun ω => by
    rw [hΦ]; show solv p.K i p.x₀ p.c₀ _ _ _ = _
    rw [hpc]
    exact solv_eq hF1 hdiv hiN p.K hx0 hx (hFp ω) (MiP.FBd.mono' (fbd_pt hFpB ω) (by linarith))
  have hCr : ∀ ω, p.CritF i (Fp ω) := fun ω => (datEq _ _ M N i hiN p.K p.x₀ _ _ _ _ (hFp ω)).2.2 i le_rfl hiN
  have hbd : ∀ x, prj N i x = q → (s.prod w.discs).NB x (fun ω => f q (Φ (discV w R ω) (fstO ω))) B := fun x hxq => by
    refine (hf.bd _ hs Fp hCr hFpB x).congr fun ω => ?_
    rw [hΦp, hxq]
  -- every point of the ball is a value of the discs
  have hpt : ∀ v ∈ Metric.ball (0 : L → ℂ) R, ∀ ω, ∃ ω' : (s.prod w.discs).Om, fstO ω' = ω ∧ discV w R ω' = v := fun v hv ω => by
    have hv' : ∀ u, ‖v u‖ < R := fun u => (norm_le_pi_norm v u).trans_lt (mem_ball_zero_iff.1 hv)
    refine ⟨pairO (s' := w.discs) ω fun u : L => (⟨v u / R, by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]; exact (div_le_one hR).2 (hv' u).le⟩ : Disc), rfl, funext fun u => ?_⟩
    show (R : ℂ) * (v u / R) = v u
    have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
  -- holomorphy in the labels
  have hhol : ∀ ω, DifferentiableOn ℂ (fun v => f q (Φ v ω)) (Metric.ball 0 R) := fun ω => by
    let e := Fintype.equivFin L
    let T : (Fin (Fintype.card L) → ℂ) →ₗ[ℂ] (L → ℂ) := LinearMap.funLeft ℂ ℂ e
    let T' : (L → ℂ) →ₗ[ℂ] (Fin (Fintype.card L) → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
    have hTd : Differentiable ℂ T := (LinearMap.toContinuousLinearMap T).differentiable
    have hTd' : Differentiable ℂ T' := (LinearMap.toContinuousLinearMap T').differentiable
    have hTT : ∀ v, T (T' v) = v := fun v => funext fun u => by
      show v (e.symm (e u)) = v u
      rw [e.symm_apply_apply]
    let U : Set (Fin (Fintype.card L) → ℂ) := T ⁻¹' Metric.ball 0 R
    have hU : IsOpen U := Metric.isOpen_ball.preimage hTd.continuous
    have h1 : ∀ z ∈ U, Crit p.K i p.x₀ (Φ (T z) ω) ((F ω).dat i p.x₀ + Dz (T z)) ((F ω).dat' i p.x₀ + Dz' (T z)) (Qb N i (F ω).α + Db (T z)) ∧ p.CritF i (Φ (T z) ω) ∧ FBd N i (SysPt _) (fun _ => Φ (T z) ω) cf := fun z hz => by
      obtain ⟨ω', e1, e2⟩ := hpt (T z) hz ω
      have e3 := hΦp ω'
      rw [e1, e2] at e3
      have e4 := hFpd ω'
      rw [e2, e1] at e4
      rw [e3]
      exact ⟨e4, hCr ω', fbd_pt hFpB ω'⟩
    have hd := hHol M N i hdiv hiN p.K p.x₀ hx0 hx _ U (fun z => Φ (T z) ω) _ _ _ hU (fun z hz => ⟨(h1 z hz).1, MiP.FBd.mono' (h1 z hz).2.2 (by linarith)⟩)
      (fun y => ⟨((differentiable_const _).add ((lin_diff Dz y).comp hTd)).differentiableOn, ((differentiable_const _).add ((lin_diff Dz' y).comp hTd)).differentiableOn⟩)
      (fun b => ((differentiable_const _).add ((lin_diff Db b).comp hTd)).differentiableOn)
    have h2 := hf.hol _ U (fun z => Φ (T z) ω) hU (fun z hz => (h1 z hz).2) hd.1 hd.2 q
    have h3 := h2.comp (s := Metric.ball 0 R) hTd'.differentiableOn fun v hv => by
      show T (T' v) ∈ Metric.ball 0 R
      rwa [hTT]
    refine h3.congr fun v _ => ?_
    show f q (Φ v ω) = f q (Φ (T (T' v)) ω)
    rw [hTT]
  -- the discs of half the radius
  have hbd2 : ∀ x, prj N i x = q → (s.prod w.discs).NB x (fun ω => f q (Φ (discV w (R / 2) ω) (fstO ω))) B := fun x hxq => by
    refine (NB_sub (hbd x hxq) fun i => match i with
      | Sum.inl i => fun t => t
      | Sum.inr u => fun t => (⟨(show Disc from t).1 / 2, by
          have := (show Disc from t).2
          rw [norm_div]; have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2]; linarith⟩ : Disc)).congr fun ω => ?_
    show f q (Φ (discV w (R / 2) ω) (fstO ω)) = f q (Φ _ (fstO ω))
    congr 2
    funext u
    show ((R / 2 : ℝ) : ℂ) * (show Disc from sndO ω u).1 = (R : ℂ) * ((show Disc from sndO ω u).1 / 2)
    push_cast; ring
  obtain ⟨x₁, hx₁⟩ := MiP.fib_ne (M := M) hiN q
  obtain ⟨c, hc0', hcb, hcs⟩ := taylorNBx s w R (R / 2) B (by linarith) (by linarith) (fun v ω => f q (Φ v ω)) hhol x₁ (hbd2 x₁ hx₁)
  refine ⟨c, fun ω => ?_, fun x hxq α => hcb x (hbd2 x hxq) α, fun v hv ω => hcs v hv ω⟩
  rw [hc0' ω]
  show f q (solv p.K i p.x₀ p.c₀ ((F ω).dat i p.x₀ + Dz 0) ((F ω).dat' i p.x₀ + Dz' 0) (Qb N i (F ω).α + Db 0)) = f q (F ω)
  rw [map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, hpc,
    solv_eq hF1 hdiv hiN p.K hx0 hx (hF ω) (MiP.FBd.mono' (fbd_pt hFb ω) (by linarith))]


namespace TaP

open NewLeanP5 (cd dT)

/-! ## distances: the coarse distance is at most the fine distance in units of the coarse lattice, plus one -/

section
variable {n : ℕ} [NeZero n]

theorem dT_bl_low (x x' : Si (5 * n)) : 5 * dT (bl x) (bl x') ≤ dT x x' + 4 := by
  suffices h : ∀ i, 5 * cd (bl x i) (bl x' i) ≤ dT x x' + 4 by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin 3)) Finset.univ_nonempty (fun i => cd (bl x i) (bl x' i))
    have h1 : dT (bl x) (bl x') = cd (bl x i) (bl x' i) := hi
    rw [h1]; exact h i
  intro i
  obtain ⟨k, hk, e⟩ := MiP.cd_ex (x i) (x' i)
  have h1 := MiP.cd_le x x' i
  have ho := (off x i).isLt
  have ho' := (off x' i).isLt
  have hx : ∀ z : Si (5 * n), z i = ((5 * (bl z i).val + (off z i : ℕ) : ℕ) : ZMod (5 * n)) := fun z => by
    conv_lhs => rw [← AvP.pt_bl_off z]
    rfl
  have h2 : ((k - (5 * ((bl x i).val : ℤ) + (off x i : ℤ)) + (5 * ((bl x' i).val : ℤ) + (off x' i : ℤ)) : ℤ) : ZMod (5 * n)) = 0 := by
    push_cast
    rw [hk, hx x, hx x']
    push_cast; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨m, hm⟩ := h2
  push_cast at hm
  have h3 : 5 * (((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + n * m) = k - (off x i : ℤ) + (off x' i : ℤ) := by linear_combination -hm
  have h4 := MiP.cd_cast (a := bl x i) (b := bl x' i) (((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + n * m) (by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring)
  omega

end

section
variable {M N : ℕ} [NeZero M]

theorem dT_prj_low {i : ℕ} (hi : i ≤ N) (x x' : Si (side M N)) : 5 ^ (N - i) * dT (prj N i x) (prj N i x') + 1 ≤ dT x x' + 5 ^ (N - i) := by
  induction hk : N - i generalizing i with
  | zero =>
    have : i = N := by omega
    subst this
    rw [MiP.prj_self, MiP.prj_self]; simp
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have h2 : 5 * dT (prj N i x) (prj N i x') ≤ dT (prj N (i + 1) x) (prj N (i + 1) x') + 4 := by
      have hiN : i < N := by omega
      rw [MiP.prj_lt hiN x, MiP.prj_lt hiN x']; exact dT_bl_low (n := side M i) _ _
    have h3 : 5 ^ k * (5 * dT (prj N i x) (prj N i x')) ≤ 5 ^ k * (dT (prj N (i + 1) x) (prj N (i + 1) x') + 4) := Nat.mul_le_mul_left _ h2
    have h4 : 5 ^ (k + 1) * dT (prj N i x) (prj N i x') = 5 ^ k * (5 * dT (prj N i x) (prj N i x')) := by ring
    have h5 : 5 ^ k * (dT (prj N (i + 1) x) (prj N (i + 1) x') + 4) = 5 ^ k * dT (prj N (i + 1) x) (prj N (i + 1) x') + 4 * 5 ^ k := by ring
    have h6 : 5 ^ (k + 1) = 5 * 5 ^ k := by ring
    omega

/-- **the projection of a network**: the network of the coarse lattice is at most the network of the fine lattice, in units of the coarse lattice, plus one for every edge of the reduced network. -/
theorem net_prj {L : Type} {i : ℕ} (hi : i ≤ N) (cb : L → Si (side M i)) (x : Si (side M N)) (S : Finset L) :
    5 ^ (N - i) * netp dT (fun u => {cb u}) (prj N i x) S ≤ netp dT (fun u => MiP.fib N i (cb u)) x S + 5 ^ (N - i) * (2 * S.card + 1) := by
  have hne : ∀ u, (MiP.fib N i (cb u)).Nonempty := fun u => by
    obtain ⟨z, hz⟩ := MiP.fib_ne hi (cb u); exact ⟨z, MiP.mem_fib.2 hz⟩
  obtain ⟨G, A, -, hA, hconn, hlen, hGA, hAS⟩ := steinerRed dT (fun u => MiP.fib N i (cb u)) MiP.cubesT hne x S
  have hmap : ∀ y, NmP.Conn G x y → NmP.Conn (G.image fun e => (prj N i e.1, prj N i e.2)) (prj N i x) (prj N i y) := fun y hy => by
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact ih.tail (hbc.imp (fun h => Finset.mem_image.2 ⟨_, h, rfl⟩) fun h => Finset.mem_image.2 ⟨_, h, rfl⟩)
  have h1 : netp dT (fun u => {cb u}) (prj N i x) S ≤ ∑ e ∈ G.image (fun e => (prj N i e.1, prj N i e.2)), dT e.1 e.2 :=
    Nat.sInf_le ⟨_, rfl, fun u hu => by
      obtain ⟨z, hz, hzA⟩ := hA u hu
      refine ⟨cb u, Finset.mem_singleton_self _, ?_⟩
      have h := hmap z (hconn z hzA)
      rwa [MiP.mem_fib.1 hz] at h⟩
  have h2 : ∑ e ∈ G.image (fun e => (prj N i e.1, prj N i e.2)), dT e.1 e.2 ≤ ∑ e ∈ G, dT (prj N i e.1) (prj N i e.2) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h3 : 5 ^ (N - i) * ∑ e ∈ G, dT (prj N i e.1) (prj N i e.2) ≤ ∑ e ∈ G, (dT e.1 e.2 + 5 ^ (N - i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by have := dT_prj_low hi e.1 e.2; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h3
  calc _ ≤ 5 ^ (N - i) * ∑ e ∈ G, dT (prj N i e.1) (prj N i e.2) := Nat.mul_le_mul_left _ (h1.trans h2)
    _ ≤ _ := h3
    _ ≤ _ := Nat.add_le_add hlen (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hGA.trans hAS))

/-! ## the weights of the labels -/

/-- the weights of the labels on the fine sites: the network to the blocks of the labels, with the rate `gL` in units of the coarse lattice. -/
def lbW {L : Type} {i : ℕ} (hi : i ≤ N) (cb : L → Si (side M i)) (gL : ℝ) (hg : 0 ≤ gL) : Wts (Si (side M N)) L :=
  netWts dT (fun u => MiP.fib N i (cb u)) (fun _ => 1) (gL * (1 / 5 : ℝ) ^ (N - i)) (fun u => by
    obtain ⟨z, hz⟩ := MiP.fib_ne hi (cb u); exact ⟨z, MiP.mem_fib.2 hz⟩) (fun _ => le_refl 1) (by positivity)

theorem lbW_wt {L : Type} {i : ℕ} (hi : i ≤ N) (cb : L → Si (side M i)) (gL : ℝ) (hg : 0 ≤ gL) (x : Si (side M N)) (S : Finset L) :
    (lbW hi cb gL hg).wt x S = Real.exp (gL * (1 / 5 : ℝ) ^ (N - i) * (netp dT (fun u => MiP.fib N i (cb u)) x S : ℝ)) := by
  show (∏ _i ∈ S, (1 : ℝ)) * _ = _
  rw [Finset.prod_const_one, one_mul]

theorem pow_cancel (κ : ℕ) : (1 / 5 : ℝ) ^ κ * 5 ^ κ = 1 := by rw [← mul_pow]; norm_num

/-- the weight of the labels is at least the weight of the network on the coarse lattice, up to a constant for every label. -/
theorem lbW_low {L : Type} {i : ℕ} (hi : i ≤ N) (cb : L → Si (side M i)) (gL : ℝ) (hg : 0 ≤ gL) (hg1 : gL ≤ 1) (x : Si (side M N)) (S : Finset L) :
    Real.exp (gL * (netp dT (fun u => {cb u}) (prj N i x) S : ℝ)) ≤ 27 ^ S.card * (lbW hi cb gL hg).wt x S := by
  rw [lbW_wt]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [netp_empty, netp_empty]; simp
  · have h1 : (5 : ℝ) ^ (N - i) * (netp dT (fun u => {cb u}) (prj N i x) S : ℝ) ≤ (netp dT (fun u => MiP.fib N i (cb u)) x S : ℝ) + 5 ^ (N - i) * (2 * S.card + 1) := by
      exact_mod_cast net_prj hi cb x S
    have h2 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    have h3 := pow_cancel (N - i)
    have h4 : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - i) := by positivity
    have h5 : (netp dT (fun u => {cb u}) (prj N i x) S : ℝ) ≤ (1 / 5 : ℝ) ^ (N - i) * (netp dT (fun u => MiP.fib N i (cb u)) x S : ℝ) + (2 * S.card + 1) := by
      calc (netp dT (fun u => {cb u}) (prj N i x) S : ℝ) = (1 / 5 : ℝ) ^ (N - i) * (5 ^ (N - i) * (netp dT (fun u => {cb u}) (prj N i x) S : ℝ)) := by rw [← mul_assoc, h3, one_mul]
        _ ≤ (1 / 5 : ℝ) ^ (N - i) * ((netp dT (fun u => MiP.fib N i (cb u)) x S : ℝ) + 5 ^ (N - i) * (2 * S.card + 1)) := mul_le_mul_of_nonneg_left h1 h4.le
        _ = _ := by rw [mul_add, ← mul_assoc ((1 / 5 : ℝ) ^ (N - i)) (5 ^ (N - i)), h3, one_mul]
    have h6 : (27 : ℝ) ^ S.card = 3 ^ (3 * S.card) := by rw [pow_mul]; norm_num
    rw [h6]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (MiP.expn_le (3 * S.card)) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : gL * (2 * (S.card : ℝ) + 1) ≤ 1 * (3 * S.card) := mul_le_mul hg1 (by linarith) (by positivity) zero_le_one
    calc _ ≤ gL * ((1 / 5 : ℝ) ^ (N - i) * (netp dT (fun u => MiP.fib N i (cb u)) x S : ℝ) + (2 * S.card + 1)) := mul_le_mul_of_nonneg_left h5 hg
      _ = gL * (1 / 5 : ℝ) ^ (N - i) * (netp dT (fun u => MiP.fib N i (cb u)) x S : ℝ) + gL * (2 * S.card + 1) := by ring
      _ ≤ _ := by push_cast; linarith

/-- one label, at the distance `k` in units of the coarse lattice. -/
theorem lab_NB {L : Type} [Fintype L] {i : ℕ} (hi : i ≤ N) (cb : L → Si (side M i)) (gL : ℝ) (hg : 0 ≤ gL) (hg1 : gL ≤ 1) (x : Si (side M N)) (u : L) (k : ℕ) (hk : dT (prj N i x) (cb u) ≤ k) :
    (lbW hi cb gL hg).discs.NB x (fun ξ => (show Disc from ξ u).1) (3 ^ (k + 1)) := by
  refine (Sys.NB.of_reads (s := (lbW hi cb gL hg).discs) x ({u} : Finset L) zero_le_one (fun ω ω' h => ?_) fun ω => (show Disc from ω u).2).mono ?_
  · show (show Disc from ω u).1 = (show Disc from ω' u).1
    rw [h u (Finset.mem_singleton_self u)]
  · show (lbW hi cb gL hg).wt x {u} * 1 ≤ _
    rw [mul_one, lbW_wt]
    refine le_trans (Real.exp_le_exp.2 ?_) (MiP.expn_le (k + 1))
    have h1 : netp dT (fun u => MiP.fib N i (cb u)) x {u} ≤ dT x (MiP.lft hi (cb u)) := by
      refine Nat.sInf_le ⟨{(x, MiP.lft hi (cb u))}, Finset.sum_singleton _ _, fun v hv => ?_⟩
      rw [Finset.mem_singleton.1 hv]
      exact ⟨MiP.lft hi (cb u), MiP.mem_fib.2 (MiP.prj_lft hi _), Relation.ReflTransGen.single (Or.inl (Finset.mem_singleton_self _))⟩
    have h2 := MiP.dT_prj hi x (MiP.lft hi (cb u))
    rw [MiP.prj_lft] at h2
    have h3 : netp dT (fun u => MiP.fib N i (cb u)) x {u} ≤ 5 ^ (N - i) * (k + 1) := by
      have : 5 ^ (N - i) * (dT (prj N i x) (cb u) + 1) ≤ 5 ^ (N - i) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have h4 : (netp dT (fun u => MiP.fib N i (cb u)) x {u} : ℝ) ≤ 5 ^ (N - i) * (k + 1) := by exact_mod_cast h3
    calc _ ≤ gL * (1 / 5 : ℝ) ^ (N - i) * (5 ^ (N - i) * (k + 1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = gL * (((1 / 5 : ℝ) ^ (N - i) * 5 ^ (N - i)) * (k + 1)) := by ring
      _ = gL * (k + 1) := by rw [pow_cancel, one_mul]
      _ ≤ 1 * (k + 1) := mul_le_mul_of_nonneg_right hg1 (by positivity)
      _ = _ := by push_cast; ring

end

/-! ## the displacements of a step as linear maps -/

section
variable {n : ℕ} [NeZero n]

def dsZL (ε : ℝ) : (Lb n → ℂ) →ₗ[ℂ] (Si (5 * n) → ℂ) where
  toFun := dsZ ε
  map_add' y y' := by funext x; simp only [dsZ, Pi.add_apply]; ring
  map_smul' c y := by funext x; simp only [dsZ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def dsZL' (ε : ℝ) : (Lb n → ℂ) →ₗ[ℂ] (Si (5 * n) → ℂ) where
  toFun := dsZ' ε
  map_add' y y' := by funext x; simp only [dsZ', Pi.add_apply]; ring
  map_smul' c y := by funext x; simp only [dsZ', Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [NeZero n] in
theorem ext0_add (y y' : frB n → ℂ) (b : Bo (5 * n)) : EnG.ext0 (fun b => y b + y' b) b = EnG.ext0 y b + EnG.ext0 y' b := by
  unfold EnG.ext0; split_ifs <;> simp

omit [NeZero n] in
theorem ext0_smul (c : ℂ) (y : frB n → ℂ) (b : Bo (5 * n)) : EnG.ext0 (fun b => c * y b) b = c * EnG.ext0 y b := by
  unfold EnG.ext0; split_ifs <;> simp

theorem extB_add (y y' : frB n → ℂ) (b : Bo (5 * n)) : extB (fun b => y b + y' b) b = extB y b + extB y' b := by
  have h : qbar (EnG.ext0 fun b => y b + y' b) = fun c => qbar (EnG.ext0 y) c + qbar (EnG.ext0 y') c := by
    funext c; simp only [qbar, ext0_add, Finset.sum_add_distrib, mul_add]
  rw [EnG.extB_eq, EnG.extB_eq, EnG.extB_eq, h, ext0_add]
  unfold EnG.faceF; split_ifs <;> ring

theorem extB_smul (c : ℂ) (y : frB n → ℂ) (b : Bo (5 * n)) : extB (fun b => c * y b) b = c * extB y b := by
  have h : qbar (EnG.ext0 fun b => c * y b) = fun e => c * qbar (EnG.ext0 y) e := by
    funext e; rw [← EnG.qbar_smul]; congr 1; funext b; exact ext0_smul c y b
  rw [EnG.extB_eq, EnG.extB_eq, h, ext0_smul]
  unfold EnG.faceF; split_ifs <;> ring

def dsBL (ε : ℝ) : (Lb n → ℂ) →ₗ[ℂ] (Bo (5 * n) → ℂ) where
  toFun := dsB ε
  map_add' y y' := by
    funext b
    show (ε : ℂ) * extB (fun b => y (Sum.inr b) + y' (Sum.inr b)) b = ε * _ + ε * _
    rw [extB_add]; ring
  map_smul' c y := by
    funext b
    show (ε : ℂ) * extB (fun b => c * y (Sum.inr b)) b = c * (ε * _)
    rw [extB_smul]; ring

/-- the points of a line of the average are at distance at most 8 from the points of the block. -/
theorem dT_line (y : Si (5 * n)) (t : Offs) (s : ℕ) (hs : s < 5) (μ : Fin 3) : dT y (pt (bl y) t + s • ev (5 * n) μ) ≤ 8 := by
  have h1 := MiP.dT_bl y (pt (bl y) t)
  rw [AvP.bl_pt, MiP.dT_self] at h1
  have h2 := MiP.dT_ev (pt (bl y) t) s μ
  have h3 := MiP.dT_tri y (pt (bl y) t) (pt (bl y) t + s • ev (5 * n) μ)
  omega

/-- a displacement of the angles reads labels at distance at most 8. -/
theorem extB_NB {Q : Type} {s : Sys Q} {q : Q} {P : ℝ} (hP : 0 ≤ P) (Y : s.Om → frB n → ℂ) (b : Bo (5 * n)) (h : ∀ b' : frB n, dT b.1 b'.1.1 ≤ 8 → s.NB q (fun ω => Y ω b') P) :
    s.NB q (fun ω => extB (Y ω) b) (6 * P) := by
  have h0 : ∀ b' : Bo (5 * n), dT b.1 b'.1 ≤ 8 → s.NB q (fun ω => EnG.ext0 (Y ω) b') P := fun b' hb' => by
    unfold EnG.ext0
    split_ifs with hb
    · exact h ⟨b', hb⟩ hb'
    · exact ((Sys.NB.const q (0 : ℂ)).mono (by rw [norm_zero]; exact hP))
  have h1 : s.NB q (fun ω => EnG.faceF (qbar (EnG.ext0 (Y ω))) b) P := by
    unfold EnG.faceF
    split_ifs
    · have h2 := ((Sys.NB.sum (s := s) (q := q) (univ : Finset Offs) (F := fun t ω => ∑ s ∈ range 5, EnG.ext0 (Y ω) (pt (bl b.1) t + s • ev (5 * n) b.2, b.2)) (B := fun _ => ∑ _s ∈ range 5, P) fun t _ =>
        Sys.NB.sum (range 5) fun s hs => h0 _ (dT_line b.1 t s (Finset.mem_range.1 hs) b.2))).const_mul (1 / 625 : ℂ)
      refine h2.mono (le_of_eq ?_)
      have h3 : ‖(1 / 625 : ℂ)‖ = 1 / 625 := by norm_num
      rw [h3]
      simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, card_range]; push_cast; ring
    · exact ((Sys.NB.const q (0 : ℂ)).mono (by rw [norm_zero]; exact hP))
  have h2 := (h0 b (by rw [MiP.dT_self]; omega)).sub (h1.const_mul 5)
  refine (h2.congr fun ω => EnG.extB_eq _ _).mono (le_of_eq ?_)
  have h3 : ‖(5 : ℂ)‖ = 5 := by norm_num
  rw [h3]; ring

end

end TaP


namespace TaP

open NewLeanP5 (cd dT)

section
variable {M N h : ℕ} [NeZero M]

omit [NeZero M] in
/-- a family with bounds at the height `h`, seen from the height `h+1`. -/
theorem fbd_up {s : Sys (Si (side M N))} {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hh : h < N) (H : FBd N h s F c) : FBd N (h + 1) s F (c / 2) := by
  have e : N - h = (N - (h + 1)) + 1 := by omega
  have h1 : c * (1 / 5 : ℝ) ^ (N - h) ≤ c / 2 * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
    rw [e, pow_succ]
    have : 0 ≤ c * (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
    linarith
  have h2 : c * (1 / 25 : ℝ) ^ (N - h) ≤ c / 2 * (1 / 25 : ℝ) ^ (N - (h + 1)) := by
    rw [e, pow_succ]
    have : 0 ≤ c * (1 / 25 : ℝ) ^ (N - (h + 1)) := by positivity
    linarith
  exact ⟨fun x => (H.ψ_le x).mono h1, fun x => (H.ψ'_le x).mono h1, fun b => (H.dψ_le b).mono h2, fun b => (H.dψ'_le b).mono h2, fun b => (H.α_le b).mono h1, fun b ν => (H.dα_le b ν).mono h2⟩

/-- the size of a label of size `2 ρ / e` in the data. -/
theorem ep_size (p : Par M N) (he : 0 < p.e₀) (ρ : ℝ) : p.ep h * (2 * ρ / p.ek h) = 2 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by
  unfold Par.ep Par.ek
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 5 ≠ 0 := by positivity
  have h1 : (1 / 5 : ℝ) = (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ := by rw [← mul_inv, h5]; norm_num
  rw [h1, mul_pow, inv_pow]
  field_simp

/-- the displacements of a step, as functions of labels of size `2 ρ / e`, are of size `ρ`. -/
theorem dbd_step (p : Par M N) (he : 0 < p.e₀) (hh : h < N) {ρ gL : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ gL) (hg1 : gL ≤ 1) {τ : ℝ} (hτ : 12 * 3 ^ 9 * ρ ≤ τ) :
    DBd N (h + 1) (lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hg).discs
      (fun v => dsZL (n := side M h) (p.ep h) fun u => ((2 * ρ / p.ek h : ℝ) : ℂ) * (show Disc from v u).1)
      (fun v => dsZL' (n := side M h) (p.ep h) fun u => ((2 * ρ / p.ek h : ℝ) : ℂ) * (show Disc from v u).1)
      (fun v => dsBL (n := side M h) (p.ep h) fun u => ((2 * ρ / p.ek h : ℝ) : ℂ) * (show Disc from v u).1) τ := by
  set w := lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hg with hw
  have hek : 0 < p.ek h := by unfold Par.ek; positivity
  have hep : 0 < p.ep h := by unfold Par.ep; positivity
  have hR : 0 < 2 * ρ / p.ek h := by positivity
  have hs := ep_size (h := h) p he ρ
  set R : ℝ := 2 * ρ / p.ek h with hRdef
  have hκ : (0 : ℝ) < (1 / 5 : ℝ) ^ (N - (h + 1)) := by positivity
  have hnR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hne : ‖((p.ep h : ℝ) : ℂ)‖ = p.ep h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep]
  -- one label
  have hlab : ∀ (x : Si (side M N)) (u : Lb (side M h)) (k : ℕ), dT (prj N (h + 1) x) (cbL u) ≤ k → w.discs.NB x (fun v => (R : ℂ) * (show Disc from v u).1) (R * 3 ^ (k + 1)) := fun x u k hk =>
    ((lab_NB (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hg hg1 x u k hk).const_mul (R : ℂ)).mono (by rw [hnR])
  have h0 : ∀ (x : Si (side M N)) (j : Fin 2), w.discs.NB x (fun v => (R : ℂ) * (show Disc from v (Sum.inl (prj N (h + 1) x, j))).1) (R * 3) := fun x j =>
    (hlab x (Sum.inl (prj N (h + 1) x, j)) 0 (le_of_eq (MiP.dT_self _))).mono (by norm_num)
  have hfin : ∀ K : ℝ, K ≤ 6 * 3 ^ 9 → p.ep h * (R * K) ≤ τ * (1 / 5 : ℝ) ^ (N - (h + 1)) := fun K hK => by
    calc p.ep h * (R * K) = (p.ep h * R) * K := by ring
      _ = 2 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1)) * K := by rw [hs]
      _ ≤ 2 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1)) * (6 * 3 ^ 9) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 12 * 3 ^ 9 * ρ * (1 / 5 : ℝ) ^ (N - (h + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hτ hκ.le
  refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
  · have h1 := ((h0 x 0).add ((h0 x 1).const_mul Complex.I)).const_mul ((p.ep h : ℝ) : ℂ)
    refine h1.mono ?_
    rw [hne, Complex.norm_I, one_mul]
    refine le_trans (le_of_eq ?_) (hfin 6 (by norm_num))
    ring
  · have h1 := ((h0 x 0).sub ((h0 x 1).const_mul Complex.I)).const_mul ((p.ep h : ℝ) : ℂ)
    refine h1.mono ?_
    rw [hne, Complex.norm_I, one_mul]
    refine le_trans (le_of_eq ?_) (hfin 6 (by norm_num))
    ring
  · have h1 := (extB_NB (n := side M h) (s := w.discs) (q := x) (P := R * 3 ^ 9) (by positivity) (fun v b => (R : ℂ) * (show Disc from v (Sum.inr b)).1) (prj N (h + 1) x, μ)
      fun b' hb' => hlab x (Sum.inr b') 8 hb').const_mul ((p.ep h : ℝ) : ℂ)
    refine h1.mono ?_
    rw [hne]
    refine le_trans (le_of_eq ?_) (hfin (6 * 3 ^ 9) le_rfl)
    ring

end

end TaP

open TaP in
/-- **Taylor coefficients in the labels of a step.** -/
theorem stepTay [LamR] : StepTay := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  obtain ⟨C₀, hC₀, hT⟩ := tayL δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  have hC₁ : 12 * 3 ^ 9 ≤ C₀ * (12 * 3 ^ 9) := le_mul_of_one_le_left (by norm_num) hC₀
  refine ⟨C₀ * (12 * 3 ^ 9), le_trans (by norm_num) hC₁, ?_⟩
  set C₁ : ℝ := C₀ * (12 * 3 ^ 9) with hC₁def
  intro M N h _ hh p P₀ hp gf cf B ρ gs gL f hgf hgfM hcf hcf2 hgs hgL hsum hρ hρc hf s hs F hF hFb
  have hC₀0 : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hgL1 : gL ≤ 1 := by linarith
  have hek : 0 < p.ek h := by unfold Par.ek; have := hp.e_pos; positivity
  have hR : 0 < 2 * ρ / p.ek h := by positivity
  have hR2 : 2 * ρ / p.ek h / 2 = ρ / p.ek h := by ring
  have hx : p.x₀ * 5 ^ (N - (h + 1)) ≤ k.c₂ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hp.x_nonneg).trans hp.x_le
  set w := lbW (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL with hw
  have hs' : SysH N (h + 1) gf (s.prod w.discs) := by
    have h1 : w.discs.Lip NewLeanP5.dT 1 (gL * (1 / 5 : ℝ) ^ (N - (h + 1))) := netWts_lip _ _ _ _ _ _
    have h2 := (prodNB s w.discs (MiP.lft (M := M) hh.le fun _ => 0)).2.2.2.1 NewLeanP5.dT 1 1 _ _ zero_le_one zero_le_one hs h1
    rw [one_mul] at h2
    refine lip_mono h2 ?_
    have e : N - h = (N - (h + 1)) + 1 := by omega
    calc gs * (1 / 5 : ℝ) ^ (N - h) + gL * (1 / 5 : ℝ) ^ (N - (h + 1)) = (gs / 5 + gL) * (1 / 5 : ℝ) ^ (N - (h + 1)) := by rw [e, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have hF' : ∀ ω, p.CritF (h + 1) (F ω) := fun ω => (datEq _ _ M N h hh.le p.K p.x₀ _ _ _ _ (hF ω)).2.2 (h + 1) (Nat.le_succ h) hh
  have hτ : 12 * 3 ^ 9 * ρ ≤ cf / C₀ := by
    rw [le_div_iff₀ hC₀0]
    calc 12 * 3 ^ 9 * ρ * C₀ = C₁ * ρ := by rw [hC₁def]; ring
      _ ≤ cf := hρc
  have hmain := hT M N (h + 1) hh p hp.hδ hp.hMc hp.hc₀ hp.div hp.x_nonneg hx gf cf B f hgf hgfM hcf hcf2 hf s (Lb (side M h)) w hs' F hF' (fbd_up hcf.le hh hFb)
    (dsZL (n := side M h) (p.ep h)) (dsZL' (n := side M h) (p.ep h)) (dsBL (n := side M h) (p.ep h)) (2 * ρ / p.ek h) hR (dbd_step p hp.e_pos hh hρ hgL hgL1 hτ)
  choose c hc0 hcb hcs using hmain
  rw [hR2] at hcb hcs
  refine ⟨c, hc0, fun x α => ?_, fun v hv q ω => hcs q v hv ω⟩
  have h1 := hcb (prj N (h + 1) x) x rfl α
  refine h1.mono ?_
  set S : Finset (Lb (side M h)) := univ.filter fun u => α u ≠ 0 with hS
  set m : ℕ := ∑ u, α u with hm
  have hW : 0 < w.wt x S := zero_lt_one.trans_le (w.one_le x S)
  have hpw : 0 < (ρ / p.ek h) ^ m := by positivity
  have hB : 0 ≤ B := by
    by_contra hB
    have h2 := h1.nonneg
    have h3 : 2 ^ S.card * B / ((ρ / p.ek h) ^ m * w.wt x S) < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (not_le.1 hB)) (mul_pos hpw hW)
    linarith
  have hlow : Real.exp (gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) ≤ 27 ^ S.card * w.wt x S := lbW_low (M := M) (N := N) (i := h + 1) hh (fun u : Lb (side M h) => cbL u) gL hgL hgL1 x S
  have hinv : (w.wt x S)⁻¹ ≤ 27 ^ S.card * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hW (Real.exp_pos _), one_mul]
    exact hlow
  have h54 : (54 : ℝ) ^ S.card ≤ C₁ ^ S.card := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hC₁) _
  have he : ((ρ / p.ek h) ^ m)⁻¹ = (p.ek h / ρ) ^ m := by rw [← inv_pow, inv_div]
  calc 2 ^ S.card * B / ((ρ / p.ek h) ^ m * w.wt x S) = 2 ^ S.card * B * (p.ek h / ρ) ^ m * (w.wt x S)⁻¹ := by rw [← he]; field_simp
    _ ≤ 2 ^ S.card * B * (p.ek h / ρ) ^ m * (27 ^ S.card * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ))) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = B * 54 ^ S.card * (p.ek h / ρ) ^ m * Real.exp (-gL * (netL (n := side M h) (prj N (h + 1) x) S : ℝ)) := by
      rw [show (54 : ℝ) = 2 * 27 by norm_num, mul_pow]; ring
    _ ≤ _ := by gcongr

end

end PaperLean

#print axioms PaperLean.steinerRed
#print axioms PaperLean.tayL
#print axioms PaperLean.stepTay
