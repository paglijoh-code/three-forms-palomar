module

public import ThreeForms.Basic

@[expose] public section

/-! # Bounds for the index at one plane

The two restrictions of the Hessian used in the proof of Theorem 1.2: to the subspace `b₁₁ = 0`
in Case 1 and to `x₁ = 0` in Case 2. -/

namespace ThreeForms
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) {p : Fin 3 → E} {n m : ℕ}

lemma tri_comb (x : E) (r : Fin n → E) (a b : Fin n → ℝ) :
    tri ω x (∑ i, a i • r i) (∑ j, b j • r j) = ∑ i, ∑ j, a i * b j * tri ω x (r i) (r j) := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (tri ω x) (fun _ _ _ => tri_add2 ω _ _ _ _)
    (fun _ _ _ => tri_smul2 ω _ _ _ _) (fun _ _ _ => tri_add3 ω _ _ _ _)
    (fun _ _ _ => tri_smul3 ω _ _ _ _)
  change B _ _ = ∑ i, ∑ j, a i * b j * B (r i) (r j)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The tangent vector with components `x i = ∑ a, b i a • r a`. -/
noncomputable def comb (r : Fin n → (span p)ᗮ) : (Fin 3 → Fin n → ℝ) →ₗ[ℝ] Tan p :=
  LinearMap.pi fun i => Fintype.linearCombination ℝ r ∘ₗ LinearMap.proj i

lemma comb_injective {r : Fin n → (span p)ᗮ} (hr : Orthonormal ℝ r) :
    Function.Injective (comb r) := fun b c h => by
  funext i
  exact hr.linearIndependent.fintypeLinearCombination_injective (congrFun h i)

lemma hess_comb {r : Fin n → (span p)ᗮ} (hr : Orthonormal ℝ r) (b : Fin 3 → Fin n → ℝ) :
    hess ω p (comb r b) = -tri ω (p 0) (p 1) (p 2) * ∑ i, ∑ a, b i a ^ 2
      + 2 * ((∑ i, ∑ j, b 1 i * b 2 j * tri ω (p 0) (r i) (r j))
        + (∑ i, ∑ j, b 2 i * b 0 j * tri ω (p 1) (r i) (r j))
        + (∑ i, ∑ j, b 0 i * b 1 j * tri ω (p 2) (r i) (r j))) := by
  have e : ∀ i, ((comb r b i : (span p)ᗮ) : E) = ∑ a, b i a • (r a : E) := fun i => by
    simp [comb, Fintype.linearCombination_apply]
  have hr' : Orthonormal ℝ fun a => (r a : E) := hr.comp_linearIsometry (span p)ᗮ.subtypeₗᵢ
  rw [hess_apply]
  simp only [e, tri_comb]
  congr 3
  funext i
  rw [hr'.inner_sum]
  simp [sq]

variable [FiniteDimensional ℝ E]

lemma finrank_tan (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p) : finrank ℝ (Tan p) = 12 := by
  have h := (span p).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hp.linearIndependent, hE, Fintype.card_fin] at h
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Lemma 2.3, first half, for the Hessian. -/
lemma le_index (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p) (hs : (hess ω p).radical = ⊥)
    {r : Fin n → (span p)ᗮ} (hr : Orthonormal ℝ r) (L : (Fin 8 → ℝ) →ₗ[ℝ] Fin 3 → Fin n → ℝ)
    (hL : Function.Injective L) (h : ∀ v, hess ω p (comb r (L v)) ≤ 0) : 8 ≤ index ω p := by
  have h1 := sigPos_le (hess ω p) (comb r ∘ₗ L) ((comb_injective hr).comp hL) h
  have h2 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hess ω p)
  rw [hs, finrank_bot] at h2
  rw [finrank_tan hE hp] at h1 h2
  rw [finrank_fin_fun] at h1
  unfold index
  omega

/-- Lemma 2.3, second half, for the Hessian. -/
lemma index_le (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p)
    {r : Fin n → (span p)ᗮ} (hr : Orthonormal ℝ r) (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → Fin n → ℝ)
    (hL : Function.Injective L) (h : ∀ v, 0 ≤ hess ω p (comb r (L v))) : index ω p ≤ 8 := by
  have h1 := sigNeg_le (hess ω p) (comb r ∘ₗ L) ((comb_injective hr).comp hL) h
  rw [finrank_tan hE hp, finrank_fin_fun] at h1
  unfold index
  omega

lemma pair_le {g : ℝ} (hg : g ^ 2 ≤ 1) (x y : ℝ) : 2 * g * (x * y) ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - g * y), mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg y)]

lemma exists_sign {g : ℝ} (hg : 1 ≤ g ^ 2) : ∃ e : ℝ, e ^ 2 = 1 ∧ 1 ≤ e * g := by
  rcases le_total 0 g with h | h
  · exact ⟨1, by norm_num, by nlinarith⟩
  · exact ⟨-1, by norm_num, by nlinarith⟩

section Case1
variable (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p) {r : Fin 3 → (span p)ᗮ}
  (hr : Orthonormal ℝ r) {h g0 g1 g2 : ℝ} (hh : tri ω (p 0) (p 1) (p 2) = h) (h0 : 0 < h)
  (T0 : ∀ a, tri ω (p a) (r 1) (r 2) = ![h * g0, 0, 0] a)
  (T1 : ∀ a, tri ω (p a) (r 2) (r 0) = ![0, h * g1, 0] a)
  (T2 : ∀ a, tri ω (p a) (r 0) (r 1) = ![0, 0, h * g2] a)
include hE hp hr hh h0 T0 T1 T2

omit [FiniteDimensional ℝ E] hE hp h0 in
lemma hess_case1 (b : Fin 3 → Fin 3 → ℝ) : hess ω p (comb r b) = -h * (∑ i, ∑ a, b i a ^ 2)
    + 2 * h * (g0 * (b 1 1 * b 2 2 - b 1 2 * b 2 1) + g1 * (b 2 2 * b 0 0 - b 2 0 * b 0 2)
      + g2 * (b 0 0 * b 1 1 - b 0 1 * b 1 0)) := by
  have T0' : ∀ a, tri ω (p a) (r 2) (r 1) = -![h * g0, 0, 0] a := fun a => by rw [tri_swap23, T0]
  have T1' : ∀ a, tri ω (p a) (r 0) (r 2) = -![0, h * g1, 0] a := fun a => by rw [tri_swap23, T1]
  have T2' : ∀ a, tri ω (p a) (r 1) (r 0) = -![0, 0, h * g2] a := fun a => by rw [tri_swap23, T2]
  rw [hess_comb ω hr, hh]
  simp only [Fin.sum_univ_three, T0, T1, T2, T0', T1', T2', tri_self23]
  simp
  ring

/-- Case 1 with `δ ≥ 0`. -/
lemma case1_ge (hs : (hess ω p).radical = ⊥) (G0 : g0 ^ 2 ≤ 1) (G1 : g1 ^ 2 ≤ 1)
    (G2 : g2 ^ 2 ≤ 1) : 8 ≤ index ω p := by
  let L : (Fin 8 → ℝ) →ₗ[ℝ] Fin 3 → Fin 3 → ℝ := IsLinearMap.mk'
    (fun v => ![![0, v 0, v 1], ![v 2, v 3, v 4], ![v 5, v 6, v 7]])
    ⟨fun v w => by ext i a; fin_cases i <;> fin_cases a <;> simp,
      fun c v => by ext i a; fin_cases i <;> fin_cases a <;> simp⟩
  refine le_index ω hE hp hs hr L (fun v w e => ?_) fun v => ?_
  · have k : ∀ i a, L v i a = L w i a := fun i a => by rw [e]
    ext i
    fin_cases i
    exacts [k 0 1, k 0 2, k 1 0, k 1 1, k 1 2, k 2 0, k 2 1, k 2 2]
  · rw [hess_case1 ω hr hh T0 T1 T2]
    have e : L v = ![![0, v 0, v 1], ![v 2, v 3, v 4], ![v 5, v 6, v 7]] := rfl
    simp only [e, Fin.sum_univ_three]
    simp
    have a1 := pair_le G0 (v 3) (v 7)
    have a2 := pair_le G0 (v 4) (-v 6)
    have a3 := pair_le G1 (v 5) (-v 1)
    have a4 := pair_le G2 (v 0) (-v 2)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add a1 a2) (add_le_add a3 a4)) h0.le]

/-- Case 1 with `δ ≤ 0`. -/
lemma case1_le (G0 : 1 ≤ g0 ^ 2) (G1 : 1 ≤ g1 ^ 2) (G2 : 1 ≤ g2 ^ 2) : index ω p ≤ 8 := by
  obtain ⟨e0, s0, G0⟩ := exists_sign G0
  obtain ⟨e1, s1, G1⟩ := exists_sign G1
  obtain ⟨e2, s2, G2⟩ := exists_sign G2
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → Fin 3 → ℝ := IsLinearMap.mk'
    (fun v => ![![0, v 2, v 1], ![-e2 * v 2, v 3, v 0], ![-e1 * v 1, -e0 * v 0, e0 * v 3]])
    ⟨fun v w => by ext i a; fin_cases i <;> fin_cases a <;> simp <;> ring,
      fun c v => by ext i a; fin_cases i <;> fin_cases a <;> simp <;> ring⟩
  refine index_le ω hE hp hr L (fun v w e => ?_) fun v => ?_
  · have k : ∀ i a, L v i a = L w i a := fun i a => by rw [e]
    ext i
    fin_cases i
    exacts [k 1 2, k 0 2, k 0 1, k 1 1]
  · rw [hess_case1 ω hr hh T0 T1 T2]
    have e : L v = ![![0, v 2, v 1], ![-e2 * v 2, v 3, v 0], ![-e1 * v 1, -e0 * v 0, e0 * v 3]] := rfl
    simp only [e, Fin.sum_univ_three]
    simp
    have : 0 ≤ 2 * h * ((e0 * g0 - 1) * (v 0 ^ 2 + v 3 ^ 2) + (e1 * g1 - 1) * v 1 ^ 2
        + (e2 * g2 - 1) * v 2 ^ 2) := by
      have := sub_nonneg.mpr G0; have := sub_nonneg.mpr G1; have := sub_nonneg.mpr G2
      positivity
    simp only [mul_pow, s0, s1, s2]
    linarith

end Case1

section Case2
variable (hE : finrank ℝ E = 7) (hp : Orthonormal ℝ p) {r : Fin 4 → (span p)ᗮ}
  (hr : Orthonormal ℝ r) {h g l : ℝ} (hh : tri ω (p 0) (p 1) (p 2) = h) (h0 : 0 < h)
  (T01 : tri ω (p 0) (r 0) (r 1) = h * g) (T23 : tri ω (p 0) (r 2) (r 3) = h * l)
  (T02 : tri ω (p 0) (r 0) (r 2) = 0) (T03 : tri ω (p 0) (r 0) (r 3) = 0)
  (T12 : tri ω (p 0) (r 1) (r 2) = 0) (T13 : tri ω (p 0) (r 1) (r 3) = 0)
include hE hp hr hh h0 T01 T23 T02 T03 T12 T13

omit [FiniteDimensional ℝ E] hE hp h0 in
lemma hess_case2 (b : Fin 3 → Fin 4 → ℝ) (b0 : b 0 = 0) :
    hess ω p (comb r b) = -h * (∑ a, b 1 a ^ 2 + ∑ a, b 2 a ^ 2)
    + 2 * h * (g * (b 1 0 * b 2 1 - b 1 1 * b 2 0) + l * (b 1 2 * b 2 3 - b 1 3 * b 2 2)) := by
  have T := tri_swap23 ω (p 0)
  rw [hess_comb ω hr, hh]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, b0, T01, T23, T02, T03, T12, T13, tri_self23,
    T (r 0) (r 1), T (r 0) (r 2), T (r 0) (r 3), T (r 1) (r 2), T (r 1) (r 3), T (r 2) (r 3)]
  simp
  ring

/-- Case 2 with `λ ≤ h`. -/
lemma case2_ge (hs : (hess ω p).radical = ⊥) (G : g ^ 2 ≤ 1) (H : l ^ 2 ≤ 1) :
    8 ≤ index ω p := by
  let L : (Fin 8 → ℝ) →ₗ[ℝ] Fin 3 → Fin 4 → ℝ := IsLinearMap.mk'
    (fun v => ![0, ![v 0, v 1, v 2, v 3], ![v 4, v 5, v 6, v 7]])
    ⟨fun v w => by ext i a; fin_cases i <;> fin_cases a <;> simp,
      fun c v => by ext i a; fin_cases i <;> fin_cases a <;> simp⟩
  refine le_index ω hE hp hs hr L (fun v w e => ?_) fun v => ?_
  · have k : ∀ i a, L v i a = L w i a := fun i a => by rw [e]
    ext i
    fin_cases i
    exacts [k 1 0, k 1 1, k 1 2, k 1 3, k 2 0, k 2 1, k 2 2, k 2 3]
  · rw [hess_case2 ω hr hh T01 T23 T02 T03 T12 T13 _ rfl]
    have e : L v = ![0, ![v 0, v 1, v 2, v 3], ![v 4, v 5, v 6, v 7]] := rfl
    simp only [e, Fin.sum_univ_four]
    simp
    have a1 := pair_le G (v 0) (v 5)
    have a2 := pair_le G (v 1) (-v 4)
    have a3 := pair_le H (v 2) (v 7)
    have a4 := pair_le H (v 3) (-v 6)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add a1 a2) (add_le_add a3 a4)) h0.le]

/-- Case 2 with `λ ≥ h`. -/
lemma case2_le (G : 1 ≤ g ^ 2) (H : 1 ≤ l ^ 2) : index ω p ≤ 8 := by
  obtain ⟨e0, s0, G⟩ := exists_sign G
  obtain ⟨e1, s1, H⟩ := exists_sign H
  let L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → Fin 4 → ℝ := IsLinearMap.mk'
    (fun v => ![0, ![v 0, v 1, v 2, v 3], ![-e0 * v 1, e0 * v 0, -e1 * v 3, e1 * v 2]])
    ⟨fun v w => by ext i a; fin_cases i <;> fin_cases a <;> simp <;> ring,
      fun c v => by ext i a; fin_cases i <;> fin_cases a <;> simp <;> ring⟩
  refine index_le ω hE hp hr L (fun v w e => ?_) fun v => ?_
  · have k : ∀ i a, L v i a = L w i a := fun i a => by rw [e]
    ext i
    fin_cases i
    exacts [k 1 0, k 1 1, k 1 2, k 1 3]
  · rw [hess_case2 ω hr hh T01 T23 T02 T03 T12 T13 _ rfl]
    have e : L v = ![0, ![v 0, v 1, v 2, v 3], ![-e0 * v 1, e0 * v 0, -e1 * v 3, e1 * v 2]] := rfl
    simp only [e, Fin.sum_univ_four]
    simp
    have : 0 ≤ 2 * h * ((e0 * g - 1) * (v 0 ^ 2 + v 1 ^ 2) + (e1 * l - 1) * (v 2 ^ 2 + v 3 ^ 2)) := by
      have := sub_nonneg.mpr G; have := sub_nonneg.mpr H
      positivity
    simp only [mul_pow, s0, s1]
    linarith

end Case2

end ThreeForms
