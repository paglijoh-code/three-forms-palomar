# Critical planes of positive three-forms: no equal heights across index 8

> **Only Theorem 1.2 of the paper is covered.** The main result of the paper, Theorem 1.1 (two forms with the same
> Morse counts in different components), is **not** formalized. Neither are Corollary 1.3 and Theorem 1.4.

A three-form `ω` on Euclidean `ℝ⁷` gives a function `f_ω` on oriented three-planes: its value at `W` is `ω(p₁, p₂, p₃)`
for an oriented orthonormal basis of `W`. A critical plane is *simple* if the Hessian there is nondegenerate. Its *index*
is the number of negative squares of the Hessian, a number from 0 to 12.

## What is proved

`Challenge.lean` states one theorem and `Solution.lean` proves it.

| Declaration | Statement | In the paper |
| --- | --- | --- |
| `ThreeForms.theorem_1_2` | For a positive three-form, a simple critical plane of index at most 7 and one of index at least 9, both oriented to have positive height, have different heights. | Theorem 1.2 |

**What is not proved.**

- Theorem 1.1, the main result of the paper: two regular positive three-forms with the same Morse counts in different
  components. It rests on Theorem 1.4 and on computer certificates, which are not formalized either.
- Corollary 1.3, that the number of inverted pairs is constant on each component.
- Theorem 1.4, the count of 21 complex planes.
- The remark of Section 3 that index 8 cannot be included, with its examples.
- Section 5, with the two explicit forms and their heights and indices, and the certificates of Section 6.
- The other remarks, and the last statement of Lemma 2.1, that two critical planes meet in dimension at most one: the
  proof here does without it.

The library also contains proofs of formula (1.1), of Lemma 2.2, of the first two statements of Lemma 2.1, and that
height and Hessian do not depend on the oriented basis. They support the theorem and its definitions and are not
listed as results of this project.

## The source

Johnny Paglino, *Equal Morse counts in distinct components of regular positive three-forms on ℝ⁷*,
[hexagon:2612.12818](https://hexagonmath.org/abs/2612.12818), version 1. The numbers here are those of the paper. No
result is assumed.

The proof comes from the repository
[gap-algebras-three-forms](https://github.com/paglijoh-code/gap-algebras-three-forms), folder `lean/Planes`, which the
paper names. Names and file layout have changed.

## Differences from the paper

- An oriented plane is given by an orthonormal basis `p` of it, a map from `Fin 3` to `E7`. The theorem holds for all
  choices of bases.
- The Hessian `hess` is defined by the formula of Lemma 2.2, as a quadratic form on triples of vectors perpendicular
  to the plane. That it gives the second derivatives of `f_ω` at the plane is proved in the library as
  `ThreeForms.hessian`, along each line in the coordinates of Lemma 2.2. The Grassmannian is not built as a manifold.
- `Critical` says that the derivative of `f_ω` along every line in these coordinates is zero. It is equivalent to
  formula (1.1), which the library proves as `ThreeForms.critical_iff`.
- The index is Mathlib's `sigNeg`, the largest dimension of a subspace on which the Hessian is negative definite,
  instead of a number of eigenvalues.
- The paper counts each critical plane once, with the orientation of positive height. Here the two heights are assumed
  to be positive.
- Positivity of `ω` is a hypothesis, as in the paper, but the proof does not use it: once the heights are positive,
  the statement holds for every three-form. Two hypotheses of the Lean theorem (positivity of the form and of the
  second height) are therefore unused.
- The proof follows the paper, with small changes: the bases are chosen so that the skew operator of Case 2 is not
  needed.

## Files

| File in `ThreeForms/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | The definitions of `Challenge.lean`, repeated | Section 1, Lemma 2.2 |
| `Basic.lean` | Alternating forms; the Hessian in coordinates; bounds for the index | Lemma 2.3 |
| `Hessian.lean` | Critical planes are the planes closed under the product; the Hessian | (1.1), (2.1), Lemma 2.2 |
| `Positive.lean` | Positive forms have no critical plane of height zero | Lemma 2.1 |
| `Frames.lean` | Change of basis; two planes with diagonal pairing | Section 3 |
| `Index.lean` | Two restrictions of the Hessian at one plane | Section 3 |
| `Main.lean` | The two cases of the proof | Section 3 |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The results were discovered with AI research tools, directed by the author. The text of the paper and the Lean
files were written mainly by AI tools. **No person has checked the proof line by line, and there has been no peer
review.**

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The one `sorry` in `Challenge.lean` is deliberate:
that file only states the theorem.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
