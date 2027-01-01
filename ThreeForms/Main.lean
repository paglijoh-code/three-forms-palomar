module

public import ThreeForms.Index
public import ThreeForms.Frames
public import ThreeForms.Positive

@[expose] public section

/-! # Theorem 1.2

Two simple critical planes of the same positive height have both index at least `8` or both index
at most `8`. This holds for every three-form. -/

namespace ThreeForms
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) {p q : Fin 3 → E} {c : Fin 3 → ℝ} {h : ℝ}

lemma tri_sub2 (x y y' z : E) : tri ω x (y - y') z = tri ω x y z - tri ω x y' z := by
  rw [eq_sub_iff_add_eq, ← tri_add2, sub_add_cancel]

/-- The unit vector `(q i - c i p i) / s i`. -/
noncomputable def rv (p q : Fin 3 → E) (c : Fin 3 → ℝ) (i : Fin 3) : E :=
  (√(1 - c i ^ 2))⁻¹ • (q i - c i • p i)

section
variable (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q)
  (hc : ∀ i j, inner ℝ (p i) (q j) = if i = j then c i else 0)
include hp hc

lemma rv_perp (i : Fin 3) : rv p q c i ∈ (span p)ᗮ := mem_perp fun j => by
  rw [rv, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hc,
    orthonormal_iff_ite.mp hp]
  split_ifs with e
  · rw [e]; ring
  · ring

include hq

lemma rv_inner {i j : Fin 3} (hi : c i ^ 2 < 1) :
    inner ℝ (rv p q c i) (rv p q c j) = if i = j then 1 else 0 := by
  have hc' : ∀ i j, inner ℝ (q i) (p j) = if j = i then c j else 0 := fun i j => by
    rw [real_inner_comm, hc]
  simp only [rv, real_inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left, hc,
    hc', orthonormal_iff_ite.mp hp, orthonormal_iff_ite.mp hq]
  by_cases e : i = j
  · subst e
    have hs : √(1 - c i ^ 2) ^ 2 = 1 - c i ^ 2 := Real.sq_sqrt (by linarith)
    have : √(1 - c i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    simp only [ite_true]
    field_simp
    linarith
  · simp only [ite_eq_right e, ite_eq_right (Ne.symm e)]
    ring

omit hp hq hc in
lemma q_eq {i : Fin 3} (hi : c i ^ 2 < 1) :
    q i = c i • p i + √(1 - c i ^ 2) • rv p q c i := by
  rw [rv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', one_smul]
  abel

omit hq in
/-- The value of `ω` on `p a` and two of the vectors `r`. -/
lemma tri_rv (cp : Critical ω p) {j k : Fin 3} (hj : c j ^ 2 < 1) (hk : c k ^ 2 < 1) (a : Fin 3) :
    tri ω (p a) (rv p q c j) (rv p q c k) =
      (tri ω (p a) (q j) (q k) - c j * c k * tri ω (p a) (p j) (p k))
        / (√(1 - c j ^ 2) * √(1 - c k ^ 2)) := by
  have cl := fun i j z => (critical_iff ω hp).mp cp _ (mem_span i) _ (mem_span j) z
  have h1 := cl a j _ (rv_perp hp hc k)
  have h2 : tri ω (p a) (rv p q c j) (p k) = 0 := by
    rw [tri_swap23, cl a k _ (rv_perp hp hc j), neg_zero]
  have sj := (Real.sqrt_pos.mpr (sub_pos.mpr hj)).ne'
  have sk := (Real.sqrt_pos.mpr (sub_pos.mpr hk)).ne'
  rw [eq_div_iff (mul_ne_zero sj sk)]
  rw [q_eq (p := p) (q := q) hj, q_eq (p := p) (q := q) hk]
  simp only [tri_add2, tri_add3, tri_smul2, tri_smul3, h1, h2]
  ring

end

/-- The coefficient `g` of (3.1). -/
noncomputable def gc (c : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  (c i - c j * c k) / (√(1 - c j ^ 2) * √(1 - c k ^ 2))

/-- The number `δ` of (3.1). -/
def dl (c : Fin 3 → ℝ) : ℝ := 1 - c 0 ^ 2 - c 1 ^ 2 - c 2 ^ 2 + 2 * c 0 * c 1 * c 2

lemma gc_sq {i j k : Fin 3} (hj : c j ^ 2 < 1) (hk : c k ^ 2 < 1)
    (hd : 1 - c i ^ 2 - c j ^ 2 - c k ^ 2 + 2 * c i * c j * c k = dl c) :
    (gc c i j k ^ 2 ≤ 1 ↔ 0 ≤ dl c) ∧ (1 ≤ gc c i j k ^ 2 ↔ dl c ≤ 0) := by
  have pos : 0 < (1 - c j ^ 2) * (1 - c k ^ 2) := mul_pos (by linarith) (by linarith)
  have e : gc c i j k ^ 2 = (c i - c j * c k) ^ 2 / ((1 - c j ^ 2) * (1 - c k ^ 2)) := by
    rw [gc, div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  rw [e, div_le_one pos, one_le_div pos, ← hd]
  constructor <;> constructor <;> intro _ <;> nlinarith

section
variable [FiniteDimensional ℝ E] (hE : finrank ℝ E = 7)
  (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q)
  (hc : ∀ i j, inner ℝ (p i) (q j) = if i = j then c i else 0)
  (cp : Critical ω p) (cq : Critical ω q)
  (tp : tri ω (p 0) (p 1) (p 2) = h) (tq : tri ω (q 0) (q 1) (q 2) = h) (h0 : 0 < h)
include hE hp hq hc cp cq tp tq h0

/-- Case 1 at one of the two planes. -/
lemma half1 (H : ∀ i, c i ^ 2 < 1) :
    (0 ≤ dl c → (hess ω p).radical = ⊥ → 8 ≤ index ω p) ∧ (dl c ≤ 0 → index ω p ≤ 8) := by
  let r : Fin 3 → (span p)ᗮ := fun i => ⟨_, rv_perp hp hc i⟩
  have hr : Orthonormal ℝ r := orthonormal_iff_ite.mpr fun i j => rv_inner hp hq hc (H i)
  have Cp := cross ω hp cp
  have Cq := cross ω hq cq
  rw [tp] at Cp
  rw [tq] at Cq
  have op := orthonormal_iff_ite.mp hp
  have hc' : ∀ i j, inner ℝ (q i) (p j) = if j = i then c j else 0 := fun i j => by
    rw [real_inner_comm, hc]
  have T0 : ∀ a, tri ω (p a) (r 1) (r 2) = ![h * gc c 0 1 2, 0, 0] a := fun a => by
    rw [tri_rv ω hp hc cp (H 1) (H 2), ← tri_rot, (Cq _).1, ← tri_rot, (Cp _).1, hc', op]
    fin_cases a <;> simp [gc]; ring
  have T1 : ∀ a, tri ω (p a) (r 2) (r 0) = ![0, h * gc c 1 2 0, 0] a := fun a => by
    rw [tri_rv ω hp hc cp (H 2) (H 0), ← tri_rot, (Cq _).2.1, ← tri_rot, (Cp _).2.1, hc', op]
    fin_cases a <;> simp [gc]; ring
  have T2 : ∀ a, tri ω (p a) (r 0) (r 1) = ![0, 0, h * gc c 2 0 1] a := fun a => by
    rw [tri_rv ω hp hc cp (H 0) (H 1), ← tri_rot, (Cq _).2.2, ← tri_rot, (Cp _).2.2, hc', op]
    fin_cases a <;> simp [gc]; ring
  have g0 := gc_sq (i := 0) (H 1) (H 2) (by rw [dl])
  have g1 := gc_sq (i := 1) (H 2) (H 0) (by rw [dl]; ring)
  have g2 := gc_sq (i := 2) (H 0) (H 1) (by rw [dl]; ring)
  exact ⟨fun d hs => case1_ge ω hE hp hr tp h0 T0 T1 T2 hs (g0.1.2 d) (g1.1.2 d) (g2.1.2 d),
    fun d => case1_le ω hE hp hr tp h0 T0 T1 T2 (g0.2.2 d) (g1.2.2 d) (g2.2.2 d)⟩

omit [FiniteDimensional ℝ E] hE in
lemma common (H : c 0 ^ 2 = 1) : q 0 = c 0 • p 0 ∧ c 2 = c 0 * c 1 := by
  have e : q 0 = c 0 • p 0 := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (p 0) (q 0), hc, orthonormal_iff_ite.mp hp, orthonormal_iff_ite.mp hq]
    simp
    linarith
  refine ⟨e, ?_⟩
  have h1 := (cross ω hp cp (q 1)).2.1
  have h2 := (cross ω hq cq (p 2)).2.2
  rw [tp, hc] at h1
  rw [tq, real_inner_comm, hc, e, tri_smul1, tri_swap23, tri_swap12, neg_neg, h1] at h2
  simp only [ite_true] at h2
  exact mul_left_cancel₀ h0.ne' (by linarith)

/-- Case 2 at one of the two planes. The vectors `t` span the complement of `W + V`. -/
lemma half2 (H0 : c 0 ^ 2 = 1) (H1 : c 1 ^ 2 < 1) (H2 : c 2 ^ 2 < 1) {t : Fin 2 → E}
    (ht : Orthonormal ℝ t) (hpt : ∀ i j, inner ℝ (p i) (t j) = 0)
    (hqt : ∀ i j, inner ℝ (q i) (t j) = 0) :
    (tri ω (p 0) (t 0) (t 1) ^ 2 ≤ h ^ 2 → (hess ω p).radical = ⊥ → 8 ≤ index ω p) ∧
      (h ^ 2 ≤ tri ω (p 0) (t 0) (t 1) ^ 2 → index ω p ≤ 8) := by
  obtain ⟨e, c2⟩ := common ω hp hq hc cp cq tp tq h0 H0
  let r : Fin 4 → (span p)ᗮ := ![⟨_, rv_perp hp hc 1⟩, ⟨_, rv_perp hp hc 2⟩,
    ⟨t 0, mem_perp fun i => hpt i 0⟩, ⟨t 1, mem_perp fun i => hpt i 1⟩]
  have rt : ∀ i j, inner ℝ (rv p q c i) (t j) = 0 := fun i j => by
    rw [rv, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hpt, hqt]; ring
  have tr : ∀ i j, inner ℝ (t j) (rv p q c i) = 0 := fun i j => by rw [real_inner_comm, rt]
  have ot := orthonormal_iff_ite.mp ht
  have hr : Orthonormal ℝ r := orthonormal_iff_ite.mpr fun i j => by
    rw [Submodule.coe_inner]
    fin_cases i <;> fin_cases j <;>
      simp only [r, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, rt, tr, ot,
        rv_inner hp hq hc H1, rv_inner hp hq hc H2] <;> simp
  have Cp := cross ω hp cp
  have Cq := cross ω hq cq
  rw [tp] at Cp
  rw [tq] at Cq
  have T01 : tri ω (p 0) (r 0) (r 1) = h * gc c 0 1 2 := by
    change tri ω (p 0) (rv p q c 1) (rv p q c 2) = _
    rw [tri_rv ω hp hc cp H1 H2, ← tri_rot, (Cq _).1, tp, real_inner_comm, hc, gc]
    simp; ring
  have c0 : c 0 ≠ 0 := fun h => by rw [h] at H0; norm_num at H0
  have Tq1 : ∀ j, tri ω (p 0) (q 1) (t j) = 0 := fun j => by
    have := (Cq (t j)).2.2
    rw [e, tri_smul1, hqt, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left c0
  have Tq2 : ∀ j, tri ω (p 0) (q 2) (t j) = 0 := fun j => by
    have := (Cq (t j)).2.1
    rw [e, tri_smul2, hqt, mul_zero] at this
    rw [tri_swap12, (mul_eq_zero.mp this).resolve_left c0, neg_zero]
  have Tr1 : ∀ j, tri ω (p 0) (rv p q c 1) (t j) = 0 := fun j => by
    rw [rv, tri_smul2, tri_sub2, tri_smul2, Tq1, (Cp _).2.2, hpt]; ring
  have Tr2 : ∀ j, tri ω (p 0) (rv p q c 2) (t j) = 0 := fun j => by
    rw [rv, tri_smul2, tri_sub2, tri_smul2, Tq2, tri_swap12, (Cp _).2.1,
      hpt]; ring
  have T23 : tri ω (p 0) (r 2) (r 3) = h * (tri ω (p 0) (t 0) (t 1) / h) :=
    (mul_div_cancel₀ _ h0.ne').symm
  have d : dl c = 0 := by rw [dl, c2]; linear_combination (-1 + c 1 ^ 2) * H0
  have g := gc_sq (i := 0) H1 H2 (by rw [dl])
  constructor
  · intro l hs
    exact case2_ge ω hE hp hr tp h0 T01 T23 (Tr1 0) (Tr1 1) (Tr2 0) (Tr2 1) hs (g.1.2 d.ge)
      (by rw [div_pow]; exact (div_le_one (by positivity)).mpr l)
  · intro l
    exact case2_le ω hE hp hr tp h0 T01 T23 (Tr1 0) (Tr1 1) (Tr2 0) (Tr2 1) (g.2.2 d.le)
      (by rw [div_pow]; exact (one_le_div (by positivity)).mpr l)

/-- Case 2. -/
lemma case2 (hs : (hess ω p).radical = ⊥) (hs' : (hess ω q).radical = ⊥) (H0 : c 0 ^ 2 = 1)
    (hne : span q ≠ span p) :
    (8 ≤ index ω p ∧ 8 ≤ index ω q) ∨ (index ω p ≤ 8 ∧ index ω q ≤ 8) := by
  obtain ⟨e, c2⟩ := common ω hp hq hc cp cq tp tq h0 H0
  have hc' : ∀ i j, inner ℝ (q i) (p j) = if i = j then c i else 0 := fun i j => by
    rw [real_inner_comm, hc]; split_ifs with a b b
    exacts [by rw [a], absurd a.symm b, absurd b.symm a, rfl]
  have c21 : c 2 ^ 2 = c 1 ^ 2 := by rw [c2, mul_pow, H0, one_mul]
  have le : ∀ i, c i ^ 2 ≤ 1 := fun i => by
    have := abs_real_inner_le_norm (p i) (q i)
    rw [hc, hp.1, hq.1, ite_eq_left rfl, one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  have H1 : c 1 ^ 2 < 1 := (le 1).lt_of_ne fun H1 => hne <| span_eq hp hq fun i => by
    have : c i ^ 2 = 1 := by fin_cases i; exacts [H0, H1, c21.trans H1]
    have : q i = c i • p i := by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hc, hc', orthonormal_iff_ite.mp hp, orthonormal_iff_ite.mp hq]
      simp
      linarith
    rw [this]
    exact Submodule.smul_mem _ _ (mem_span i)
  have H2 : c 2 ^ 2 < 1 := c21.trans_lt H1
  obtain ⟨t, ht, hK⟩ : ∃ t : Fin 2 → E, Orthonormal ℝ t ∧ ∀ j, t j ∈ (span p ⊔ span q)ᗮ := by
    have a1 := Submodule.finrank_sup_add_finrank_inf_eq (span p) (span q)
    have a2 := (span p ⊔ span q).finrank_add_finrank_orthogonal
    have a3 : 1 ≤ finrank ℝ (span p ⊓ span q : Submodule ℝ E) := by
      rw [Submodule.one_le_finrank_iff]
      intro h
      have : q 0 ∈ span p ⊓ span q := ⟨e ▸ Submodule.smul_mem _ _ (mem_span 0), mem_span 0⟩
      rw [h, Submodule.mem_bot] at this
      exact hq.ne_zero 0 this
    rw [finrank_span hp, finrank_span hq] at a1
    rw [hE] at a2
    let b := stdOrthonormalBasis ℝ ((span p ⊔ span q)ᗮ : Submodule ℝ E)
    have hn : 2 ≤ finrank ℝ ((span p ⊔ span q)ᗮ : Submodule ℝ E) := by omega
    exact ⟨fun j => b (Fin.castLE hn j), (b.orthonormal.comp _ (Fin.castLE_injective hn)).comp_linearIsometry
      ((span p ⊔ span q)ᗮ).subtypeₗᵢ, fun j => (b _).2⟩
  have hpt : ∀ i j, inner ℝ (p i) (t j) = 0 := fun i j => hK j _ (Submodule.mem_sup_left (mem_span i))
  have hqt : ∀ i j, inner ℝ (q i) (t j) = 0 := fun i j => hK j _ (Submodule.mem_sup_right (mem_span i))
  have A := half2 ω hE hp hq hc cp cq tp tq h0 H0 H1 H2 ht hpt hqt
  have B := half2 ω hE hq hp hc' cq cp tq tp h0 H0 H1 H2 ht hqt hpt
  rw [e, tri_smul1, mul_pow, H0, one_mul] at B
  rcases le_total (tri ω (p 0) (t 0) (t 1) ^ 2) (h ^ 2) with l | l
  · exact Or.inl ⟨A.1 l hs, B.1 l hs'⟩
  · exact Or.inr ⟨A.2 l, B.2 l⟩

/-- Both cases, for frames with diagonal pairing. -/
lemma both (hs : (hess ω p).radical = ⊥) (hs' : (hess ω q).radical = ⊥)
    (H : (∀ i, c i ^ 2 < 1) ∨ c 0 ^ 2 = 1) (hne : span q ≠ span p) :
    (8 ≤ index ω p ∧ 8 ≤ index ω q) ∨ (index ω p ≤ 8 ∧ index ω q ≤ 8) := by
  rcases H with H | H
  · have hc' : ∀ i j, inner ℝ (q i) (p j) = if i = j then c i else 0 := fun i j => by
      rw [real_inner_comm, hc]; split_ifs with a b b
      exacts [by rw [a], absurd a.symm b, absurd b.symm a, rfl]
    have A := half1 ω hE hp hq hc cp cq tp tq h0 H
    have B := half1 ω hE hq hp hc' cq cp tq tp h0 H
    rcases le_total 0 (dl c) with l | l
    · exact Or.inl ⟨A.1 l hs, B.1 l hs'⟩
    · exact Or.inr ⟨A.2 l, B.2 l⟩
  · exact case2 ω hE hp hq hc cp cq tp tq h0 hs hs' H hne

end

section
variable [FiniteDimensional ℝ E]

/-- What a change of frame preserves. -/
lemma transfer {p' : Fin 3 → E} (hp : Orthonormal ℝ p) (hp' : Orthonormal ℝ p')
    (e : span p' = span p) (h0 : tri ω (p 0) (p 1) (p 2) ≠ 0)
    (ht : tri ω (p' 0) (p' 1) (p' 2) = tri ω (p 0) (p 1) (p 2)) :
    (Critical ω p → Critical ω p') ∧ ((hess ω p).radical = ⊥ → (hess ω p').radical = ⊥) ∧
      index ω p' = index ω p := by
  have eq := hess_equivalent ω hp hp' e h0 ht
  refine ⟨fun h => ?_, fun h => ?_, eq.sigNeg_eq.symm⟩
  · rw [critical_iff ω hp', e]
    exact (critical_iff ω hp).mp h
  · rw [← Submodule.finrank_eq_zero (R := ℝ), ← eq.rank_radical_eq, h, finrank_bot]

/-- Equal positive heights, for an arbitrary three-form: the two indices are on the same side
of `8`. -/
theorem index_of_equal_height (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q)
    (cp : Critical ω p) (cq : Critical ω q) (sp : Simple ω p) (sq : Simple ω q)
    (h0 : 0 < height ω p) (heq : height ω p = height ω q) (hne : span q ≠ span p) :
    (8 ≤ index ω p ∧ 8 ≤ index ω q) ∨ (index ω p ≤ 8 ∧ index ω q ≤ 8) := by
  rw [height_of_orthonormal ω hp] at h0 heq
  rw [height_of_orthonormal ω hq] at heq
  have h0' := heq ▸ h0
  obtain ⟨a, b, c, ha, hb, ea, eb, ta, tb, hc⟩ := svd ω hp hq
  obtain ⟨ca, sa, ia⟩ := transfer ω hp ha ea h0.ne' ta
  obtain ⟨cb, sb, ib⟩ := transfer ω hq hb eb h0'.ne' tb
  have hne' : span b ≠ span a := by rwa [ea, eb]
  rw [← ia, ← ib]
  have le : ∀ i, c i ^ 2 ≤ 1 := fun i => by
    have := abs_real_inner_le_norm (a i) (b i)
    rw [hc, ha.1, hb.1, ite_eq_left rfl, one_mul] at this
    exact (sq_le_one_iff_abs_le_one _).mpr this
  by_cases H : ∀ i, c i ^ 2 < 1
  · exact both ω hE ha hb hc (ca cp) (cb cq) ta (tb.trans heq.symm) h0 (sa sp.1) (sb sq.1)
      (Or.inl H) hne'
  obtain ⟨i, hi⟩ := not_forall.mp H
  have hi : c i ^ 2 = 1 := le_antisymm (le i) (not_lt.mp hi)
  -- rotate the frames so that the common vector comes first
  have rot : ∀ (v : Fin 3 → E) (i : Fin 3), Orthonormal ℝ v →
      Orthonormal ℝ (fun j => v (j + i)) ∧ span (fun j => v (j + i)) = span v ∧
      tri ω (v (0 + i)) (v (1 + i)) (v (2 + i)) = tri ω (v 0) (v 1) (v 2) := fun v i hv => by
    have o := hv.comp (fun j => j + i) (add_left_injective i)
    refine ⟨o, span_eq hv o fun j => mem_span _, ?_⟩
    fin_cases i
    · rfl
    · exact tri_rot ω (v 0) (v 1) (v 2)
    · exact (tri_rot ω (v 2) (v 0) (v 1)).symm
  obtain ⟨oa, ea', ta'⟩ := rot a i ha
  obtain ⟨ob, eb', tb'⟩ := rot b i hb
  obtain ⟨ca', sa', ia'⟩ := transfer ω ha oa ea' (ta ▸ h0.ne') ta'
  obtain ⟨cb', sb', ib'⟩ := transfer ω hb ob eb' (tb ▸ h0'.ne') tb'
  rw [← ia', ← ib']
  refine both ω (c := fun j => c (j + i)) hE oa ob (fun j k => ?_) (ca' (ca cp)) (cb' (cb cq))
    (ta'.trans ta) ((tb'.trans tb).trans heq.symm) h0 (sa' (sa sp.1)) (sb' (sb sq.1))
    (Or.inr (by simpa using hi)) (by rwa [ea', eb'])
  rw [hc]
  simp only [add_left_inj]

/-- Theorem 1.2 without positivity of the form. -/
theorem height_ne (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q)
    (cp : Critical ω p) (cq : Critical ω q) (sp : Simple ω p) (sq : Simple ω q)
    (h0 : 0 < height ω p) (ip : index ω p ≤ 7) (iq : 9 ≤ index ω q) :
    height ω p ≠ height ω q := by
  intro heq
  by_cases e : span q = span p
  · rw [height_of_orthonormal ω hp] at h0 heq
    rw [height_of_orthonormal ω hq] at heq
    have := (transfer ω hp hq e h0.ne' heq.symm).2.2
    omega
  · have := index_of_equal_height ω hE hp hq cp cq sp sq h0 heq e
    omega

end

end ThreeForms
