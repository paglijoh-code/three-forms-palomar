module

public import ThreeForms

@[expose] public section

/-!
# Proof of the theorem stated in `Challenge.lean`

Only Theorem 1.2 of the paper is covered. The definitions are in `ThreeForms/Statement.lean`.
-/

namespace ThreeForms

/-- **Theorem 1.2.** Let `ω` be a positive three-form on `ℝ⁷`. Let `W` and `V` be simple critical planes,
oriented to have positive height, with `ind W ≤ 7` and `ind V ≥ 9`. Then `h(W) ≠ h(V)`.

The planes are given by orthonormal bases `p` and `q` in the chosen orientations. -/
theorem theorem_1_2 {ω : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ} (_hω : Positive ω) {p q : Fin 3 → E7}
    (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q) (cp : Critical ω p) (cq : Critical ω q)
    (sp : Simple ω p) (sq : Simple ω q) (h0 : 0 < height ω p) (_h0' : 0 < height ω q)
    (ip : index ω p ≤ 7) (iq : 9 ≤ index ω q) : height ω p ≠ height ω q :=
  height_ne ω (by simp) hp hq cp cq sp sq h0 ip iq

end ThreeForms
