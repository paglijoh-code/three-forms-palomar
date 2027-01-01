module

public import ThreeForms.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! # The height near a plane, critical planes, and Lemma 2.2

`chart ω p x` is the value of `f_ω` at the oriented plane spanned by the `p i + x i`: the value of
`ω` on this basis, divided by its volume. The planes near the plane of `p` are parametrized in this
way by the `x` near `0` in `(W^⊥)³`. -/

namespace ThreeForms
open Module

/-- First and second derivative at `0` of a cubic over the root of an even sextic. -/
lemma deriv_quot (h b c d S β γ : ℝ) :
    let f := fun t : ℝ => (h + b * t + c * t ^ 2 + d * t ^ 3) / √(1 + S * t ^ 2 + β * t ^ 4 + γ * t ^ 6)
    HasDerivAt f b 0 ∧ HasDerivAt (deriv f) (2 * c - h * S) 0 := by
  intro f
  let N := fun t : ℝ => h + b * t + c * t ^ 2 + d * t ^ 3
  let N' := fun t : ℝ => b + c * (2 * t) + d * (3 * t ^ 2)
  let D := fun t : ℝ => 1 + S * t ^ 2 + β * t ^ 4 + γ * t ^ 6
  let D' := fun t : ℝ => S * (2 * t) + β * (4 * t ^ 3) + γ * (6 * t ^ 5)
  have pw : ∀ (n : ℕ) (a t : ℝ), HasDerivAt (fun t : ℝ => a * t ^ n) (a * (n * t ^ (n - 1))) t :=
    fun n a t => (hasDerivAt_pow n t).const_mul a
  have hN : ∀ t, HasDerivAt N (N' t) t := fun t => by
    have := ((((hasDerivAt_id t).const_mul b).const_add h).add (pw 2 c t)).add (pw 3 d t)
    exact this.congr_deriv (by simp [N'])
  have hD : ∀ t, HasDerivAt D (D' t) t := fun t => by
    have := (((pw 2 S t).const_add 1).add (pw 4 β t)).add (pw 6 γ t)
    exact this.congr_deriv (by simp [D'])
  have hN' : HasDerivAt N' (2 * c) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c |>.const_add b).add
      ((pw 2 3 0).const_mul d)
    exact this.congr_deriv (by simp; ring)
  have hD' : HasDerivAt D' (2 * S) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul S).add ((pw 3 4 0).const_mul β)).add
      ((pw 5 6 0).const_mul γ)
    exact this.congr_deriv (by simp; ring)
  have D0 : D 0 = 1 := by simp [D]
  have hR : ∀ t, D t ≠ 0 → HasDerivAt (fun t => √(D t)) (D' t / (2 * √(D t))) t :=
    fun t ht => (hD t).sqrt ht
  have pos : ∀ᶠ t in nhds (0 : ℝ), 0 < D t :=
    (hD 0).continuousAt.eventually (lt_mem_nhds (by rw [D0]; exact one_pos))
  let g := fun t => (N' t * √(D t) - N t * (D' t / (2 * √(D t)))) / √(D t) ^ 2
  have hf : ∀ t, 0 < D t → HasDerivAt f (g t) t := fun t ht =>
    (hN t).div (hR t ht.ne') (Real.sqrt_pos.mpr ht).ne'
  have R0 := hR 0 (by rw [D0]; exact one_ne_zero)
  constructor
  · have := hf 0 (by rw [D0]; exact one_pos)
    exact this.congr_deriv (by simp [g, D0, N', D'])
  · have e : deriv f =ᶠ[nhds 0] g := pos.mono fun t ht => (hf t ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have s0 : √(D 0) = 1 := by rw [D0, Real.sqrt_one]
    have := ((hN'.mul R0).sub ((hN 0).mul (hD'.div (R0.const_mul 2) (by rw [s0]; norm_num)))).div
      (R0.pow 2) (by simp [s0])
    exact this.congr_deriv (by simp [s0, D', N]; ring_nf; simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (p : Fin 3 → E)

variable {p}

lemma mem_span (i : Fin 3) : p i ∈ span p := Submodule.subset_span ⟨i, rfl⟩

lemma height_of_orthonormal (hp : Orthonormal ℝ p) : height ω p = tri ω (p 0) (p 1) (p 2) := by
  have : Matrix.gram ℝ p = 1 := by
    ext i j; rw [Matrix.gram_apply, orthonormal_iff_ite.mp hp, Matrix.one_apply]
  rw [height, this, Matrix.det_one, Real.sqrt_one, div_one]

/-- `f_ω` along a line. -/
lemma chart_line (hp : Orthonormal ℝ p) (x : Tan p) : ∃ d β γ : ℝ, ∀ t : ℝ, chart ω p (t • x) =
    (tri ω (p 0) (p 1) (p 2)
      + (tri ω (x 0) (p 1) (p 2) + tri ω (p 0) (x 1) (p 2) + tri ω (p 0) (p 1) (x 2)) * t
      + (tri ω (p 0) (x 1) (x 2) + tri ω (p 1) (x 2) (x 0) + tri ω (p 2) (x 0) (x 1)) * t ^ 2
      + d * t ^ 3) / √(1 + (∑ i, inner ℝ (x i : E) (x i)) * t ^ 2 + β * t ^ 4 + γ * t ^ 6) := by
  let s := fun i j => inner ℝ (x i : E) (x j)
  refine ⟨tri ω (x 0) (x 1) (x 2),
    s 0 0 * s 1 1 + s 0 0 * s 2 2 + s 1 1 * s 2 2 - s 0 1 * s 1 0 - s 0 2 * s 2 0 - s 1 2 * s 2 1,
    s 0 0 * s 1 1 * s 2 2 - s 0 0 * s 1 2 * s 2 1 - s 0 1 * s 1 0 * s 2 2 + s 0 1 * s 1 2 * s 2 0
      + s 0 2 * s 1 0 * s 2 1 - s 0 2 * s 1 1 * s 2 0, fun t => ?_⟩
  have G : ∀ i j, Matrix.gram ℝ (fun i => p i + ((t • x) i : E)) i j
      = (if i = j then 1 else 0) + t ^ 2 * s i j := fun i j => by
    have h1 : inner ℝ (p i) (x j : E) = 0 := (x j).2 _ (mem_span i)
    have h2 : inner ℝ (x i : E) (p j) = 0 := by rw [real_inner_comm]; exact (x i).2 _ (mem_span j)
    rw [Matrix.gram_apply]
    simp only [Pi.smul_apply, Submodule.coe_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h1, h2, orthonormal_iff_ite.mp hp, s]
    ring
  rw [chart, height]
  congr 1
  · simp only [Pi.smul_apply, Submodule.coe_smul, tri_add1, tri_add2, tri_add3, tri_smul1, tri_smul2,
      tri_smul3]
    rw [tri_rot ω (x 0 : E) (p 1) (x 2), ← tri_rot ω (p 2) (x 0 : E) (x 1)]
    ring
  · congr 1
    rw [Matrix.det_fin_three]
    simp only [G, Fin.sum_univ_three, Fin.isValue]
    simp only [s, Fin.isValue, ite_true, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false]
    ring

/-- Formula (1.1): `W` is critical iff it is closed under the product. -/
theorem critical_iff (hp : Orthonormal ℝ p) :
    Critical ω p ↔ ∀ x ∈ span p, ∀ y ∈ span p, ∀ z ∈ (span p)ᗮ, tri ω x y z = 0 := by
  have D : ∀ x : Tan p, HasDerivAt (fun t : ℝ => chart ω p (t • x))
      (tri ω (x 0) (p 1) (p 2) + tri ω (p 0) (x 1) (p 2) + tri ω (p 0) (p 1) (x 2)) 0 := fun x => by
    obtain ⟨d, β, γ, e⟩ := chart_line ω hp x
    rw [funext e]
    exact (deriv_quot _ _ _ _ _ _ _).1
  constructor
  · intro h
    have k : ∀ (i : Fin 3) (z : (span p)ᗮ), _ := fun i z => (D (Pi.single i z)).unique (h _)
    have k0 : ∀ z ∈ (span p)ᗮ, tri ω (p 1) (p 2) z = 0 := fun z hz => by
      have := k 0 ⟨z, hz⟩
      rw [← tri_rot, ← tri_rot]
      simpa using this
    have k1 : ∀ z ∈ (span p)ᗮ, tri ω (p 0) (p 2) z = 0 := fun z hz => by
      have := k 1 ⟨z, hz⟩
      rw [tri_swap23, neg_eq_zero]
      simpa using this
    have k2 : ∀ z ∈ (span p)ᗮ, tri ω (p 0) (p 1) z = 0 := fun z hz => by
      have := k 2 ⟨z, hz⟩
      simpa using this
    intro x hx y hy z hz
    have b : ∀ i j, tri ω (p i) (p j) z = 0 := fun i j => by
      have a0 := k0 z hz; have a1 := k1 z hz; have a2 := k2 z hz
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        tri_self12] <;> first | assumption | (rw [tri_swap12, neg_eq_zero]; assumption)
    have b' : ∀ i, ∀ y ∈ span p, tri ω (p i) y z = 0 := fun i y hy => by
      induction hy using Submodule.span_induction with
      | mem _ h => obtain ⟨j, rfl⟩ := h; exact b i j
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [tri_add2, h1, h2, add_zero]
      | smul c _ _ h => rw [tri_smul2, h, mul_zero]
    induction hx using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact b' j y hy
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [tri_add1, h1, h2, add_zero]
    | smul c _ _ h => rw [tri_smul1, h, mul_zero]
  · intro h x
    have := D x
    rwa [← tri_rot ω (x 0 : E), h _ (mem_span 1) _ (mem_span 2) _ (x 0).2, tri_swap23 ω (p 0) (p 2),
      h _ (mem_span 0) _ (mem_span 2) _ (x 1).2, h _ (mem_span 0) _ (mem_span 1) _ (x 2).2, neg_zero,
      add_zero, add_zero] at this

lemma mem_perp {z : E} (h : ∀ i, inner ℝ (p i) z = 0) : z ∈ (span p)ᗮ := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ h' => obtain ⟨j, rfl⟩ := h'; exact h j
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul c _ _ h => rw [real_inner_smul_left, h, mul_zero]

/-- Formula (2.1). -/
lemma cross (hp : Orthonormal ℝ p) (hc : Critical ω p) (x : E) :
    tri ω (p 1) (p 2) x = tri ω (p 0) (p 1) (p 2) * inner ℝ (p 0) x ∧
    tri ω (p 2) (p 0) x = tri ω (p 0) (p 1) (p 2) * inner ℝ (p 1) x ∧
    tri ω (p 0) (p 1) x = tri ω (p 0) (p 1) (p 2) * inner ℝ (p 2) x := by
  let c := fun i => inner ℝ (p i) x
  let z := x - (c 0 • p 0 + c 1 • p 1 + c 2 • p 2)
  have hz : z ∈ (span p)ᗮ := mem_perp fun i => by
    have := orthonormal_iff_ite.mp hp
    simp only [z, inner_sub_right, inner_add_right, real_inner_smul_right, this]
    fin_cases i <;> simp [c]
  have hx : x = c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + z := by simp [z]
  have cl := fun i j => (critical_iff ω hp).mp hc _ (mem_span i) _ (mem_span j) z hz
  have r1 := tri_rot ω (p 0) (p 1) (p 2)
  have r2 := tri_rot ω (p 1) (p 2) (p 0)
  have key : ∀ i j, tri ω (p i) (p j) x = c 0 * tri ω (p i) (p j) (p 0)
      + c 1 * tri ω (p i) (p j) (p 1) + c 2 * tri ω (p i) (p j) (p 2) := fun i j => by
    rw [hx, tri_add3, tri_add3, tri_add3, tri_smul3, tri_smul3, tri_smul3, cl, add_zero]
  refine ⟨?_, ?_, ?_⟩ <;> rw [key] <;> simp only [tri_self13, tri_self23] <;>
    simp only [r1, r2, c] <;> ring

/-- **Lemma 2.2.** At a critical plane the second derivative of `f_ω` in the direction `x` is
`H(x)`. -/
theorem hessian (hp : Orthonormal ℝ p) (x : Tan p) :
    HasDerivAt (deriv fun t : ℝ => chart ω p (t • x)) (hess ω p x) 0 := by
  obtain ⟨d, β, γ, e⟩ := chart_line ω hp x
  rw [funext e]
  convert (deriv_quot _ _ _ _ _ _ _).2 using 1
  rw [hess_apply]
  ring

end ThreeForms
