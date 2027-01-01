module

public import ThreeForms.Hessian

@[expose] public section

/-! # Lemma 2.1: positive forms have no critical plane of height zero -/

namespace ThreeForms
open Module

lemma cov_apply (i j k : Fin 7) (x y z : E7) : tri (cov i j k) x y z =
    x i * y j * z k - x i * y k * z j - x j * y i * z k + x j * y k * z i + x k * y i * z j
      - x k * y j * z i := by
  have : tri (cov i j k) x y z = Matrix.det (Matrix.of fun a b => ![x, y, z] a (![i, j, k] b)) := rfl
  rw [this, Matrix.det_fin_three]
  simp

/-- The octonionic form in coordinates. -/
lemma octo_apply (x y z : E7) : tri octo x y z =
    tri (cov 0 1 2) x y z + tri (cov 0 3 4) x y z + tri (cov 1 3 5) x y z + tri (cov 2 3 6) x y z
      + tri (cov 1 4 6) x y z - tri (cov 0 5 6) x y z - tri (cov 2 4 5) x y z := rfl

/-- `‖x × y‖² = ‖x‖² ‖y‖² - ⟪x, y⟫²` for the product of the octonionic form. -/
lemma octo_cross (x y : E7) : ∃ z, tri octo x y z = (∑ i, x i ^ 2) * (∑ i, y i ^ 2)
    - (∑ i, x i * y i) ^ 2 := by
  refine ⟨WithLp.toLp 2 fun k => tri octo x y (EuclideanSpace.single k 1), ?_⟩
  simp only [octo_apply, cov_apply, Fin.sum_univ_seven]
  simp
  ring

/-- Lemma 2.1, first statement. -/
theorem exists_ne_zero {ω : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ} (hω : Positive ω) {x y : E7}
    (h : LinearIndependent ℝ ![x, y]) : ∃ z, tri ω x y z ≠ 0 := by
  obtain ⟨A, hA, rfl⟩ := hω
  have hu : IsUnit A := (LinearMap.isUnit_iff_isUnit_det A).mpr hA.ne'.isUnit
  let B : E7 ≃ₗ[ℝ] E7 := LinearEquiv.ofBijective A ((Module.End.isUnit_iff A).mp hu)
  have h' : LinearIndependent ℝ ![A x, A y] := by
    have := h.map' B.toLinearMap B.ker
    convert this using 1
    ext i : 1
    fin_cases i <;> rfl
  obtain ⟨z, hz⟩ := octo_cross (A x) (A y)
  refine ⟨B.symm z, ?_⟩
  have e : tri (octo.compLinearMap A) x y (B.symm z) = tri octo (A x) (A y) z := by
    rw [tri, tri, AlternatingMap.compLinearMap_apply]
    congr 1
    ext i : 1
    fin_cases i
    · rfl
    · rfl
    · exact B.apply_symm_apply z
  rw [e, hz]
  have ip : ∀ u v : E7, inner ℝ u v = ∑ i, u i * v i := fun u v => by
    simp [PiLp.inner_apply, mul_comm]
  have sq' : ∀ u : E7, ∑ i, u i ^ 2 = inner ℝ u u := fun u => by rw [ip]; simp only [sq]
  rw [sq', sq', ← ip]
  intro h0
  have u0 : inner ℝ (A x) (A x) • A y - inner ℝ (A x) (A y) • A x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (A x) (A y)]
    linear_combination inner ℝ (A x) (A x) * h0
  have := (LinearIndependent.pair_iff.mp h') (-inner ℝ (A x) (A y)) (inner ℝ (A x) (A x))
    (by rw [neg_smul, neg_add_eq_sub]; exact u0)
  exact h'.ne_zero 0 (inner_self_eq_zero.mp this.2)

/-- Lemma 2.1, second statement: a critical plane of a positive form has nonzero height. -/
theorem height_ne_zero {ω : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ} (hω : Positive ω) {p : Fin 3 → E7}
    (hp : Orthonormal ℝ p) (hc : Critical ω p) : height ω p ≠ 0 := by
  intro h0
  rw [height_of_orthonormal ω hp] at h0
  have li : LinearIndependent ℝ ![p 0, p 1] := by
    have := hp.linearIndependent.comp ![0, 1] (by decide)
    convert this using 1
    ext i : 1
    fin_cases i <;> rfl
  obtain ⟨z, hz⟩ := exists_ne_zero hω li
  have := (cross ω hp hc z).2.2
  rw [h0, zero_mul] at this
  exact hz this

end ThreeForms
