module

public import ThreeForms.Hessian
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Change of frame

The height, criticality and the Hessian depend only on the oriented plane. Two planes have
orthonormal frames, with the given orientations, for which the pairing is diagonal. -/

namespace ThreeForms
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) {p p' q : Fin 3 → E}

/-- The triple with rows `∑ j, R i j • v j`. -/
def row (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → E) (i : Fin 3) : E := ∑ j, R i j • v j

lemma tri_eq (v : Fin 3 → E) : tri ω (v 0) (v 1) (v 2) = ω v := by
  rw [tri]; congr 1; ext i; fin_cases i <;> rfl

lemma map_row (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → E) : ω (row R v) = R.det * ω v := by
  let L := Fintype.linearCombination ℝ v
  have h := (ω.compLinearMap L).eq_smul_basis_det (Pi.basisFun ℝ (Fin 3))
  have h1 : (ω.compLinearMap L) (Pi.basisFun ℝ (Fin 3)) = ω v := by
    rw [AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    simp [L, Fintype.linearCombination_apply, Pi.single_apply]
  calc ω (row R v) = (ω.compLinearMap L) R := rfl
    _ = (ω v • (Pi.basisFun ℝ (Fin 3)).det) R := by rw [h, h1]
    _ = ω v * (Pi.basisFun ℝ (Fin 3)).det R := rfl
    _ = R.det * ω v := by rw [mul_comm]; congr 1; exact Pi.basisFun_det_apply R

lemma gram_row (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → E) :
    Matrix.gram ℝ (row R v) = R * Matrix.gram ℝ v * R.transpose := by
  ext i j
  simp only [Matrix.gram_apply, row, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `f_ω` depends only on the oriented plane. -/
lemma height_row {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.det = 1) (v : Fin 3 → E) :
    height ω (row R v) = height ω v := by
  rw [height, height, tri_eq, tri_eq, map_row, gram_row, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hR]
  simp

lemma finrank_span (hp : Orthonormal ℝ p) : finrank ℝ (span p) = 3 := by
  rw [finrank_span_eq_card hp.linearIndependent, Fintype.card_fin]

lemma span_eq (hp : Orthonormal ℝ p) (hp' : Orthonormal ℝ p') (h : ∀ i, p' i ∈ span p) :
    span p' = span p := by
  have : FiniteDimensional ℝ (span p) := .span_of_finite ℝ (Set.finite_range p)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact h i
  · rw [finrank_span hp, finrank_span hp']

lemma exists_row (hp : Orthonormal ℝ p) (hp' : Orthonormal ℝ p') (h : span p' = span p) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, p' = row R p ∧ (R.det = 1 ∨ R.det = -1) := by
  have : ∀ i, ∃ c : Fin 3 → ℝ, ∑ j, c j • p j = p' i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (h.le (mem_span i))
  choose R hR using this
  change Matrix (Fin 3) (Fin 3) ℝ at R
  refine ⟨R, funext fun i => (hR i).symm, ?_⟩
  have e : p' = row R p := funext fun i => (hR i).symm
  have g : ∀ {v : Fin 3 → E}, Orthonormal ℝ v → Matrix.gram ℝ v = 1 := fun hv => by
    ext i j; rw [Matrix.gram_apply, orthonormal_iff_ite.mp hv, Matrix.one_apply]
  have := gram_row R p
  rw [← e, g hp, g hp', Matrix.mul_one] at this
  have := congrArg Matrix.det this
  rw [Matrix.det_one, Matrix.det_mul, Matrix.det_transpose] at this
  exact mul_self_eq_one_iff.mp this.symm

variable [FiniteDimensional ℝ E]

/-- The Hessians in two frames of the same oriented plane are equivalent. -/
theorem hess_equivalent (hp : Orthonormal ℝ p) (hp' : Orthonormal ℝ p') (h : span p' = span p)
    (h0 : tri ω (p 0) (p 1) (p 2) ≠ 0)
    (ht : tri ω (p' 0) (p' 1) (p' 2) = tri ω (p 0) (p 1) (p 2)) :
    (hess ω p).Equivalent (hess ω p') := by
  obtain ⟨R, e, hR⟩ := exists_row hp hp' h
  have d : R.det = 1 := by
    rw [tri_eq, tri_eq, e, map_row] at ht
    rw [tri_eq] at h0
    exact mul_right_cancel₀ h0 (ht.trans (one_mul _).symm)
  have mem : ∀ (x : Tan p) i, row R (fun j => (x j : E)) i ∈ (span p')ᗮ := fun x i => by
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (x j).2
  let Φ : Tan p →ₗ[ℝ] Tan p' := IsLinearMap.mk' (fun x i => ⟨_, mem x i⟩)
    ⟨fun x y => by ext i; simp [row, Finset.sum_add_distrib],
      fun c x => by ext i; simp [row, Finset.smul_sum, smul_comm c]⟩
  have hΦ : ∀ x, (fun i => (Φ x i : E)) = row R fun j => (x j : E) := fun x => rfl
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 := hΦ x
    rw [hx] at h1
    have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (by rw [d]; exact isUnit_one)
    funext i
    apply Subtype.ext
    have h3 : ∑ k, R⁻¹ i k • row R (fun j => (x j : E)) k = x i := by
      simp only [row, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, h2, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← h3, ← h1]
    simp
  have fr : finrank ℝ (Tan p) = finrank ℝ (Tan p') := by
    rw [finrank_pi_fintype, finrank_pi_fintype, h]
  refine ⟨⟨LinearEquiv.ofInjectiveOfFinrankEq Φ inj fr, fun x => ?_⟩⟩
  refine (hessian ω hp' (Φ x)).unique ?_
  have c : (fun t : ℝ => chart ω p' (t • Φ x)) = fun t : ℝ => chart ω p (t • x) := funext fun t => by
    refine Eq.trans ?_ (height_row ω d _)
    rw [chart]
    congr 1
    funext i
    refine (congrArg (· + _) (congrFun e i)).trans ?_
    change row R p i + t • row R (fun j => (x j : E)) i = _
    simp [row, Finset.sum_add_distrib, Finset.smul_sum, smul_comm t]
  rw [c]
  exact hessian ω hp x

omit [FiniteDimensional ℝ E] in
/-- A frame of the same oriented plane, up to one sign. -/
lemma orient (hp : Orthonormal ℝ p) (hp' : Orthonormal ℝ p') (h : ∀ i, p' i ∈ span p) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ tri ω (e • p' 0) (p' 1) (p' 2) = tri ω (p 0) (p 1) (p 2) := by
  obtain ⟨R, rfl, hR⟩ := exists_row hp hp' (span_eq hp hp' h)
  rcases hR with d | d
  · exact ⟨1, by norm_num, by rw [tri_smul1, tri_eq, tri_eq, map_row, d]; ring⟩
  · exact ⟨-1, by norm_num, by rw [tri_smul1, tri_eq, tri_eq, map_row, d]; ring⟩

omit [FiniteDimensional ℝ E] in
lemma orthonormal_sign {v : Fin 3 → E} (hv : Orthonormal ℝ v) {e : ℝ} (he : e ^ 2 = 1) :
    Orthonormal ℝ ![e • v 0, v 1, v 2] := by
  have := orthonormal_iff_ite.mp hv
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [real_inner_smul_left, real_inner_smul_right, this]
  · rw [← mul_self_eq_one_iff, norm_smul, hv.1 0, mul_one, Real.norm_eq_abs, abs_mul_abs_self, ← sq,
      he]
  · exact Or.inl (hv.1 1)
  · exact Or.inl (hv.1 2)

/-- Orthonormal frames of two planes with diagonal pairing, without orientation. -/
lemma svd_aux (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q) : ∃ (p' q' : Fin 3 → E) (c : Fin 3 → ℝ),
    Orthonormal ℝ p' ∧ Orthonormal ℝ q' ∧ (∀ i, p' i ∈ span p) ∧ (∀ i, q' i ∈ span q) ∧
    ∀ i j, inner ℝ (p' i) (q' j) = if i = j then c i else 0 := by
  let T : span p →ₗ[ℝ] span q :=
    ((span q).orthogonalProjectionOnto : E →L[ℝ] span q).toLinearMap ∘ₗ (span p).subtype
  have hT : ∀ w v, inner ℝ (T w) v = inner ℝ (w : E) (v : E) := fun w v =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v (w : E)
  have hS := T.isSymmetric_adjoint_comp_self
  let b := hS.eigenvectorBasis (finrank_span hp)
  have hb : ∀ i j, i ≠ j → inner ℝ (T (b i)) (T (b j)) = 0 := fun i j hij => by
    have : inner ℝ (T (b i)) (T (b j)) = inner ℝ (b i) ((T.adjoint ∘ₗ T) (b j)) := by
      exact (T.adjoint_inner_right (b i) (T (b j))).symm
    rw [this, hS.apply_eigenvectorBasis, real_inner_smul_right, b.orthonormal.2 hij, mul_zero]
  let v := fun i => ‖T (b i)‖⁻¹ • T (b i)
  have hv : Orthonormal ℝ (Set.domRestrict {i | T (b i) ≠ 0} v) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [Set.domRestrict_apply, v, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr i.2)
    · simp only [Set.domRestrict_apply, v, real_inner_smul_left, real_inner_smul_right]
      rw [hb _ _ fun h => hij (Subtype.ext h), mul_zero, mul_zero]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_span hq, Fintype.card_fin])
  have hTb : ∀ i, T (b i) = ‖T (b i)‖ • b' i := fun i => by
    by_cases h : T (b i) = 0
    · simp [h]
    · rw [hb' i h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  refine ⟨fun i => b i, fun i => b' i, fun i => ‖T (b i)‖,
    b.orthonormal.comp_linearIsometry (span p).subtypeₗᵢ,
    b'.orthonormal.comp_linearIsometry (span q).subtypeₗᵢ, fun i => (b i).2, fun i => (b' i).2, ?_⟩
  intro i j
  rw [← hT, hTb, real_inner_smul_left, orthonormal_iff_ite.mp b'.orthonormal]
  split_ifs <;> simp

/-- Orthonormal frames of two oriented planes with diagonal pairing. The orientation of a plane is
recorded by the sign of `ω`. -/
theorem svd (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q) : ∃ (p' q' : Fin 3 → E) (c : Fin 3 → ℝ),
    Orthonormal ℝ p' ∧ Orthonormal ℝ q' ∧ span p' = span p ∧ span q' = span q ∧
    tri ω (p' 0) (p' 1) (p' 2) = tri ω (p 0) (p 1) (p 2) ∧
    tri ω (q' 0) (q' 1) (q' 2) = tri ω (q 0) (q 1) (q 2) ∧
    ∀ i j, inner ℝ (p' i) (q' j) = if i = j then c i else 0 := by
  obtain ⟨a, b, c, ha, hb, ma, mb, h⟩ := svd_aux hp hq
  obtain ⟨e, he, ta⟩ := orient ω hp ha ma
  obtain ⟨f, hf, tb⟩ := orient ω hq hb mb
  have ha' := orthonormal_sign ha he
  have hb' := orthonormal_sign hb hf
  refine ⟨_, _, ![e * f * c 0, c 1, c 2], ha', hb', span_eq hp ha' ?_, span_eq hq hb' ?_, ta, tb, ?_⟩
  · intro i
    fin_cases i
    exacts [Submodule.smul_mem _ _ (ma 0), ma 1, ma 2]
  · intro i
    fin_cases i
    exacts [Submodule.smul_mem _ _ (mb 0), mb 1, mb 2]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [real_inner_smul_left, real_inner_smul_right, h]
    ring

end ThreeForms
