module

public import ThreeForms.Statement
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-! # First facts: alternating forms, the Hessian in coordinates, and Lemma 2.3 -/

namespace ThreeForms
open Module

section Form
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ)

@[simp] lemma tri_self12 (x z : E) : tri ω x x z = 0 := by linarith [tri_swap12 ω x x z]
@[simp] lemma tri_self23 (x z : E) : tri ω z x x = 0 := by linarith [tri_swap23 ω z x x]
@[simp] lemma tri_self13 (x z : E) : tri ω x z x = 0 := by rw [tri_swap23, tri_self12, neg_zero]
@[simp] lemma tri_zero1 (y z : E) : tri ω 0 y z = 0 := by simpa using tri_smul1 ω 0 0 y z
@[simp] lemma tri_zero2 (y z : E) : tri ω y 0 z = 0 := by simpa using tri_smul2 ω 0 y 0 z
@[simp] lemma tri_zero3 (y z : E) : tri ω y z 0 = 0 := by simpa using tri_smul3 ω 0 y z 0

end Form

section Plane
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (p : Fin 3 → E)

lemma hess_apply (x : Tan p) : hess ω p x = -tri ω (p 0) (p 1) (p 2) * ∑ i, inner ℝ (x i : E) (x i)
    + 2 * (tri ω (p 0) (x 1) (x 2) + tri ω (p 1) (x 2) (x 0) + tri ω (p 2) (x 0) (x 1)) := rfl

end Plane

section Lin
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- Lemma 2.3, second half. The form need not be nondegenerate. -/
lemma sigNeg_le (Q : QuadraticForm ℝ V) (g : S →ₗ[ℝ] V) (hg : Function.Injective g)
    (h : ∀ s, 0 ≤ Q (g s)) : sigNeg Q + finrank ℝ S ≤ finrank ℝ V := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := LinearMap.range g) (by
    rintro _ ⟨s, rfl⟩; simpa using h s)
  rwa [LinearMap.finrank_range_of_inj hg, sigPos_neg] at this

lemma sigPos_le (Q : QuadraticForm ℝ V) (g : S →ₗ[ℝ] V) (hg : Function.Injective g)
    (h : ∀ s, Q (g s) ≤ 0) : sigPos Q + finrank ℝ S ≤ finrank ℝ V := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := LinearMap.range g) (by
    rintro _ ⟨s, rfl⟩; exact h s)
  rwa [LinearMap.finrank_range_of_inj hg] at this

end Lin

end ThreeForms
