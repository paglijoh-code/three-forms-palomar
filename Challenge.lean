module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Critical planes of a positive three-form: no equal heights across index 8

**This project covers only Theorem 1.2 of the paper.** The paper is *Equal Morse counts in distinct components
of regular positive three-forms on `ℝ⁷`*, hexagon:2612.12818. Its main result, Theorem 1.1 (two forms with the
same Morse counts in different components), is **not** formalized. Corollary 1.3 and Theorem 1.4 (the count of
21 complex planes) are not formalized either.

A three-form `ω` on Euclidean `ℝ⁷` gives a function `f_ω` on oriented three-planes: its value at `W` is
`ω(p₀, p₁, p₂)` for an oriented orthonormal basis `p` of `W`. Theorem 1.2 says that for positive `ω` a
nondegenerate critical plane of index at most 7 and one of index at least 9 never have the same positive
height.

The proof is in `Solution.lean`.
-/

namespace ThreeForms

/-- Euclidean `ℝ⁷`. -/
abbrev E7 := EuclideanSpace ℝ (Fin 7)

/-! ### Three-forms -/

section Form
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `ω(x, y, z)`. The lemmas below say that it is linear in each place and alternating. They are used in the
definition of the Hessian. -/
def tri (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (x y z : E) : ℝ := ω ![x, y, z]

variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ)

omit [AddCommGroup E] [Module ℝ E] in
lemma up (x y z t : E) : Function.update ![x, y, z] 0 t = ![t, y, z] := by
  ext i; fin_cases i <;> rfl

lemma tri_add1 (x x' y z : E) : tri ω (x + x') y z = tri ω x y z + tri ω x' y z := by
  have h := ω.map_update_add ![x, y, z] 0 x x'
  rwa [up, up, up] at h
lemma tri_smul1 (c : ℝ) (x y z : E) : tri ω (c • x) y z = c * tri ω x y z := by
  have h := ω.map_update_smul ![x, y, z] 0 c x
  rwa [up, up] at h
lemma tri_swap12 (x y z : E) : tri ω y x z = - tri ω x y z := by
  have := ω.map_swap ![x, y, z] (show (0 : Fin 3) ≠ 1 by decide)
  rw [tri, tri, ← this]; congr 1; ext i; fin_cases i <;> rfl
lemma tri_swap23 (x y z : E) : tri ω x z y = - tri ω x y z := by
  have := ω.map_swap ![x, y, z] (show (1 : Fin 3) ≠ 2 by decide)
  rw [tri, tri, ← this]; congr 1; ext i; fin_cases i <;> rfl
lemma tri_rot (x y z : E) : tri ω y z x = tri ω x y z := by
  rw [tri_swap23, tri_swap12, neg_neg]
lemma tri_add2 (x y y' z : E) : tri ω x (y + y') z = tri ω x y z + tri ω x y' z := by
  rw [← tri_rot ω x (y + y') z, tri_add1, tri_rot ω x y z, tri_rot ω x y' z]
lemma tri_smul2 (c : ℝ) (x y z : E) : tri ω x (c • y) z = c * tri ω x y z := by
  rw [← tri_rot, ← tri_rot ω x y z, tri_smul1]
lemma tri_add3 (x y z z' : E) : tri ω x y (z + z') = tri ω x y z + tri ω x y z' := by
  rw [tri_rot ω (z + z') x y, tri_add1, ← tri_rot ω z x y, ← tri_rot ω z' x y]
lemma tri_smul3 (c : ℝ) (x y z : E) : tri ω x y (c • z) = c * tri ω x y z := by
  rw [tri_rot ω (c • z) x y, tri_smul1, ← tri_rot ω z x y]

/-- The form `e^{ijk}`, the determinant of the coordinates `i, j, k` of three vectors. -/
noncomputable def cov (i j k : Fin 7) : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun a => (EuclideanSpace.proj (![i, j, k] a) : E7 →L[ℝ] ℝ).toLinearMap)

/-- The octonionic form (1.2) of the paper, `e¹²³ + e¹⁴⁵ + e²⁴⁶ + e³⁴⁷ + e²⁵⁷ - e¹⁶⁷ - e³⁵⁶`. Here the
coordinates are numbered from `0`. -/
noncomputable def octo : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  cov 0 1 2 + cov 0 3 4 + cov 1 3 5 + cov 2 3 6 + cov 1 4 6 - cov 0 5 6 - cov 2 4 5

/-- `ω` is *positive*: `ω = A^* φ` for the octonionic form `φ` and a linear map `A` with `det A > 0`. -/
def Positive (ω : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ) : Prop :=
  ∃ A : E7 →ₗ[ℝ] E7, 0 < LinearMap.det A ∧ ω = octo.compLinearMap A

end Form

/-! ### Planes, critical planes and the index -/

section Plane
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (p : Fin 3 → E)

/-- The plane spanned by a frame. -/
abbrev span (p : Fin 3 → E) : Submodule ℝ E := Submodule.span ℝ (Set.range p)

/-- The tangent space at the plane `W` of the frame `p`, which is `(W^⊥)³`: the triple `x` stands for the
velocity of the planes spanned by `p i + t x i`. -/
abbrev Tan := Fin 3 → (span p)ᗮ

/-- The bilinear form of the Hessian in Lemma 2.2. -/
noncomputable def hessBilin : LinearMap.BilinMap ℝ (Tan p) ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -tri ω (p 0) (p 1) (p 2) * ∑ i, inner ℝ (x i : E) (y i)
      + 2 * (tri ω (p 0) (x 1) (y 2) + tri ω (p 1) (x 2) (y 0) + tri ω (p 2) (x 0) (y 1)))
    (fun x x' y => by
      simp only [Pi.add_apply, Submodule.coe_add, inner_add_left, tri_add2, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, Submodule.coe_smul, real_inner_smul_left, tri_smul2,
        smul_eq_mul]
      rw [← Finset.mul_sum]
      ring)
    (fun x y y' => by
      simp only [Pi.add_apply, Submodule.coe_add, inner_add_right, tri_add3, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, Submodule.coe_smul, real_inner_smul_right, tri_smul3,
        smul_eq_mul]
      rw [← Finset.mul_sum]
      ring)

/-- The quadratic form `H` of Lemma 2.2. At a critical plane it is the Hessian of `f_ω`: the library proves
this as `ThreeForms.hessian`, in the file `ThreeForms/Hessian.lean`. -/
noncomputable def hess : QuadraticForm ℝ (Tan p) := (hessBilin ω p).toQuadraticMap

/-- The value of `f_ω` at the oriented plane with basis `v`: `ω(v₀, v₁, v₂)` divided by the volume of the
basis. For an orthonormal basis this is `ω(v₀, v₁, v₂)`. -/
noncomputable def height (v : Fin 3 → E) : ℝ :=
  tri ω (v 0) (v 1) (v 2) / √(Matrix.gram ℝ v).det

/-- The function `f_ω` near the plane `W` of `p`, in the coordinates `x ∈ (W^⊥)³`: its value at the plane
spanned by the `p i + x i`. -/
noncomputable def chart (x : Tan p) : ℝ := height ω fun i => p i + x i

/-- The plane of the frame `p` is *critical*: the derivative of `f_ω` at it is zero along every line
in the coordinates `x`. -/
def Critical : Prop := ∀ x : Tan p, HasDerivAt (fun t : ℝ => chart ω p (t • x)) 0 0

/-- The *index*: the number of negative squares of the Hessian, which is the largest dimension of a subspace
on which it is negative definite. -/
noncomputable def index : ℕ := sigNeg (hess ω p)

end Plane

section Simple
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A critical plane is *simple* if its Hessian is nondegenerate. -/
def Simple (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (p : Fin 3 → E) : Prop := (hess ω p).Nondegenerate

end Simple

/-! ### The theorem -/

/-- **Theorem 1.2.** Let `ω` be a positive three-form on `ℝ⁷`. Let `W` and `V` be simple critical planes,
oriented to have positive height, with `ind W ≤ 7` and `ind V ≥ 9`. Then `h(W) ≠ h(V)`.

The planes are given by orthonormal bases `p` and `q` in the chosen orientations. -/
theorem theorem_1_2 {ω : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ} (_hω : Positive ω) {p q : Fin 3 → E7}
    (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q) (cp : Critical ω p) (cq : Critical ω q)
    (sp : Simple ω p) (sq : Simple ω q) (h0 : 0 < height ω p) (_h0' : 0 < height ω q)
    (ip : index ω p ≤ 7) (iq : 9 ≤ index ω q) : height ω p ≠ height ω q := by
  sorry

end ThreeForms
