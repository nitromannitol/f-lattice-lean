# Integer superharmonic matrices on the F-lattice

This folder contains the final edition of

> Ahmed Bou-Rabee, *Integer superharmonic matrices on the F-lattice*, [arXiv:2110.07556](https://arxiv.org/abs/2110.07556).

[Paper](farey_recursion.pdf) · [TeX source](farey_recursion.tex) · [Julia code](Code/README.md)

The edition is the latest arXiv version with corrections in Sections 5 to 8 and a new proof in Section 9. The Lean code in this repository formalizes this edition. [SOURCE-MAP.md](../SOURCE-MAP.md) lists the Lean declaration for each numbered statement.

## Changes from the arXiv version

Sections 3 and 4 and the appendix are unchanged. Statements keep their arXiv numbers, except that Lemma 8.2 is new, so Lemmas 8.2 and 8.3 of the arXiv version are Lemmas 8.3 and 8.4 here, and Section 9 is numbered anew.

**Section 1.** The subsection on code names the Lean formalization of Theorem 1.3.

**Section 2.** The outline describes the new Section 9.

**Section 5.**
- Typos, signs and labels: the translation in the definition of compatible odometers, the signs of the mixed horizontal slope changes, and the right-hand side for reversed horizontal strings.
- Lemma 5.2 asks that the offset constants sum to zero around every closed path of overlapping tiles.
- Lemma 5.4 has a proof, and the fixed offsets are stated for the first tiles of the strings.
- Lemma 5.5 compares the affine factors of the first odometers of a stacked string.
- Partial pseudo-squares (Definition 2) are decomposed along part of their boundary, and the proof of Lemma 5.7 checks the offset constants around closed paths.

**Section 6.**
- In Proposition 6.1 the tables state that d is odd. The pseudo-square clause refers to the exception to the definition of c in Lemma 6.4, and (f) and (g) use the Farey parents of the quadruple, with two corner cells removed from the subtiles when k ≥ 1.
- Proposition 6.2 and the proof of Lemma 6.1 concern finite induced subgraphs, and the proof of Lemma 6.1 is completed.
- The formulas of Lemmas 6.3, 6.5, 6.8 and 6.10 are moved to the F-lattice by a translation.
- In the alternate base cases the formulas and domains are corrected, and the translation identities are stated with their constants.
- The Laplacians in Lemmas 6.6 and 6.11 are corrected, together with their rotation identities.

**Section 7.**
- Lemma 7.1 gives the boundary words of the base case tiles.
- The proof of Lemma 7.2 is completed. The interfaces between copies of different parents form parts of stacked zero-one boundary strings, and subtiles with different parents have no cell in common.
- In the decompositions the subodometers are the tile odometers of the parent tiles, and overlaps of copies of the same parent are deleted. The two copies of a doubled parent agree on their overlap, and the partial tiles and their sides are described in the standard and alternate doublings.
- Lemma 7.3 (b) is stated in affine factors, and its proof computes the constants of the subodometers.
- The alternate tiles are anchored, which replaces the condition on c in the definition of partial pseudo-squares.
- Parts (3) to (5) of Lemma 7.4 have proofs. Part (5) is about standard subtiles of different parents.

**Section 8.**
- Three entries of the L-correction offsets are corrected. In case 01 the extra copy of the enlarged one-tile replaces a named piece, and its corner is c(T^d_{1/1}).
- The sides of the L-corrections are given in the notation of partial tiles. Tiles of an L-correction that are not consecutive do not overlap.
- The new Lemma 8.2 shows that the corrected decomposition of a corrected child covers exactly the standard tile.
- In Lemma 8.3 the L-correction is the minimum of its subodometers, taken in the order of the decomposition, with two exceptional points.
- The proof of Lemma 8.4 normalizes the subodometers and computes their constants, including those of the alternate parent and of the L-corrections.
  - It shows that the overlapping subodometers in its four cases are pairwise compatible, and that lattice adjacent alternate tile odometers are compatible.
  - It proves the translation, symmetry and rotation identities, the last up to h_0.
  - It shows that every standard tile odometer respects its strings.

**Section 9.** Section 9 is a new proof that the tile odometers extend to recurrent functions on the plane.
- The extension is built from an integer function with prescribed slopes on a second copy of Z^2. In these coordinates the standard tiles are rectangles.
- Recurrence follows from the construction (Proposition 9.1).
- The extension is identified with the tile odometers by induction on the recursion word (Proposition 9.2).
- Lemma 9.11 shows that the standard and alternate extensions differ by a function that is not affine.

## Building the PDF

Run the following from this folder with a TeX Live installation.

~~~sh
latexmk -pdf farey_recursion.tex
~~~

The bibliography is included in BibTeX form (`farey_recursion.bib`) and typeset form (`farey_recursion.bbl`).

## Julia code

The folder [Code](Code/README.md) contains Julia code that computes the standard and alternate tile odometers. From this folder, run

~~~sh
julia --project=Code Code/run_code.jl 3312 patterns.svg
julia --project=Code Code/test/runtests.jl
~~~

The first command draws the standard and alternate tiles for the word 3312, and the second runs the tests. Julia 1.7 or later is required.
