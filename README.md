# Pyramid Nim on odd widths

[![DOI](https://zenodo.org/badge/1514589230.svg)](https://doi.org/10.5281/zenodo.25792332)

**Project organizer and maintainer** &nbsp; Semen Melnikov ([JoYfanCode](https://github.com/JoYfanCode))<br>
**Version 1.0.2** &nbsp; 30 December 2026 &nbsp; | &nbsp; Lean 4.19.0 &nbsp; | &nbsp; Research materials for review

[Read the proof (PDF)](Pyramid-Nim.pdf) &nbsp; | &nbsp; [Lean source](Pyranim.lean) &nbsp; | &nbsp; [Reproduce the checks](#verification) &nbsp; | &nbsp; [Contact](#contact)

**Theorem.** Let *n* be a positive odd integer. Keep the bottom *h* rows of a triangular Pyramid Nim board of width *n*, with 0 ≤ *h* ≤ *n*. Its Sprague-Grundy value is **h mod 2**. On a full board the only winning opening is to remove the apex.

The proof uses adjacent pairs of chips. It also covers positions with a partially filled top row. The [formal theorem for graph moves](Pyranim.lean#L1128) quantifies over every admissible width and height.

> **Status and AI disclosure.** Semen Melnikov initiated the project, proposed a parallel search and authorized this release. AI systems found and assembled the mathematical arguments and produced the Lean formalization, test program and exposition. The Lean kernel checked the formal statements. Independent human peer review is pending. This release makes no claim of historical priority.

## Results and context

1. On a full triangular board of odd width n, the Sprague-Grundy value is 1. Removing the apex is the unique winning opening.
2. Keeping only the bottom h rows of that board gives value h mod 2 for 0 ≤ h ≤ n.
3. For the same odd width n, keep 2r complete bottom rows and any subset of the next row, where r ≥ 0 and 2r+1 ≤ n. If the subset contains t chips, the value is t mod 2. When t is odd, the winning moves are exactly the deletions of one of those t chips.
4. The proof gives a strategy after the opening. It maintains the pairing and parity conditions below after each of the first player's turns.

The full-board value for odd widths is the conjecture recorded in [OEIS A403522](https://oeis.org/A403522). The first two statements answer [Questions 7.1 and 7.2 of Finnegan Norris](https://github.com/12fn/pyramid-nim-conjectures/blob/6b86b587de2858e4ede2024f0822910cf1562e54/paper/paper.tex#L493-L505). The full-board value follows from the second statement, which is the odd-width part of [Conjecture 1 of Curran, Gray, Locke and Low](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=12). Neither part requires their Conjecture 2. [Norris reports counterexamples](https://github.com/12fn/pyramid-nim-conjectures) to the even-width assertion at n = 14 and to Conjecture 2 at n = 21. Norris reports the latter as a computation. The proof here is independent of both counterexamples.

## Definitions

Under normal play, the Grundy value of a position is the least nonnegative integer missing from the values of its legal options. In particular, the empty position has value 0. A move wins against optimal play precisely when it leaves value 0.

A board P is a set of intervals [i,j] with 1 ≤ i ≤ j ≤ n, closed under taking nonempty subintervals. Length means j−i+1. The bottom row consists of singletons. A present chip X = [x,y] is playable if at most one of its two parents [x−1,y] and [x,y+1] is present. Delete X and every interval containing X. The last player to move wins. See [OEIS A403522](https://oeis.org/A403522) and [Binyamin and Kniffen, definitions 1.1 and 1.2](https://arxiv.org/pdf/2611.16153#page=3).

In the original graph each chip above the bottom row points to its two children. A removable directed path has no incoming edge from outside. It has at most one vertex per level, so its bottom chip has at most one parent. Closure under incoming edges and under subintervals forces the path to contain all superintervals of its bottom chip present before the move. Conversely, if [x−1,y] is missing, every present superinterval of [x,y] starts at x. If [x,y+1] is missing, they all end at y. These superintervals form the required path. See [Paths.move_iff](Pyranim.lean#L1058). The Lean development also proves uniqueness of the value function defined directly on these graph moves.

## Short proof

For positive odd a and even b > a, pair [a,b] with [a+1,b+1]. Every even-length chip belongs to exactly one such pair in the ambient positive integer line. A board is **paired** if the two members of each pair are either both present or both absent. A chip outside the board counts as absent. Mark a chip if it is maximal under inclusion and has odd length. Let M count the marks.

**Parity lemma.** Any paired board P has Grundy value M mod 2.

Prove the lemma by induction on the number of chips, starting with the empty board.

**Marked moves.** A marked chip is legal, and deleting it removes only that chip. This preserves pairing and decreases M by one. In fact only the immediate children of the removed chip can become newly maximal, and their lengths are even.

**Two replies.** Consider any other legal move at X. If X has even length, let H = X. Otherwise X is nonmaximal and has exactly one present parent H. Either way H has even length. Let D be the other member of its pair, and let E be the intersection of H and D. The interval D cannot contain X. In the first case this would force D = H. In the second it would give a second parent of X. Thus D and E both survive the move. Both are legal replies. The common parent of H and D contains X and is therefore absent. The chip H, a parent of E, is also absent.

Every even-length chip deleted by playing X contains H. For odd X this follows because any strict superinterval contains a parent of X, and the board is closed under subintervals. H and D both contain E. In the other direction, every proper superinterval of E contains at least one of its two parents H and D. After X followed by either reply, both parents are gone. Since E has odd length, the even-length chips deleted in either line are exactly those containing E.

Write E = [a+1,b] with a odd and b even. For any pair [u,v], [u+1,v+1], the first member contains E precisely when u ≤ a+1 and v ≥ b. The second contains E precisely when u ≤ a and v ≥ b−1. Since u and a are odd while v and b are even, both tests reduce to u ≤ a and v ≥ b. Pairing is therefore restored. After replying at D, the chip E is maximal, and deleting it gives exactly the board obtained by replying at E instead.

**Induction step.** The two reply boards are both smaller and paired. Their Grundy values belong to {0,1} by induction. They differ because one is an option of the other. The board immediately after X therefore has value at least 2. If M = 0, no option has value 0, hence P has value 0. If M > 0, all marked deletions have value (M−1) mod 2 and all other moves have value at least 2. Taking the least excluded value proves the lemma.

**Application.** For odd width, paired chips are present together on a full board. Truncation by rows preserves pairing since the members of each pair have equal length. For positive h, all maximal chips lie in the highest retained row. Their length is h and there are n+1−h of them. Thus M is zero for even h and odd for odd h. For h = 0 the board is empty. On the same odd base with 2r complete rows and a partial next row, precisely its t selected chips are marked. Any other maximal chip has even length, since it is in row 2r. This proves statement 3. On a paired board with odd M the winning options are precisely the marked deletions. The only mark on a full odd board is its apex.

**Strategy.** After removing the apex, the first player has left a paired board with an even number of marks. If the opponent takes a mark, take any remaining mark. If the opponent plays a different move, form D and E as above. Reply at D if that leaves an even number of marks, otherwise reply at E. The resulting board is paired with an even number of marks. Play terminates as each move removes at least one chip.

## Verification

The Lean file uses a case analysis for the two replies and first establishes that a paired position has value at most 1. The short argument above combines the inductions. Review.restore establishes the existence of a legal reply preserving the invariant. The strategy above is stated mathematically.

| Question | Lean declaration |
| --- | --- |
| Original path game and uniqueness | Paths.move_iff, Paths.unique |
| Two replies and parity | C2.fork, Pairing.exact_value |
| Full and truncated odd widths | Paths.full_odd, Paths.truncated_odd |
| Unique winning opening | Review.unique_opening, Review.graph_opening |
| Partial top row | Review.arbitrary_top, Review.top_wins |
| Strategy invariant | Review.begin_game, Review.restore |

Run [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) from the directory containing the source. The file imports only `Init` and requires no mathlib installation.

~~~text
lean -t0 -j1 Pyranim.lean
~~~

Compare the exit status and the axiom lists to [Lean-check.txt](Lean-check.txt). The 17 printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The log includes the SHA-256 digest of the complete Lean source. The [first release](https://github.com/JoYfanCode/pyramid-nim-lean/releases/tag/v1.0.0) contains the same definitions, theorem statements and proofs. Version 1.0.1 uses English comments and the project organizer’s preferred spelling in Latin script.

An optional [independent finite test](enumerate_boards.py) uses only Python 3.10+ and can be run with the following command.

~~~text
python enumerate_boards.py
~~~

It builds the graph path moves, compares them with the interval rule, and computes the least excluded value. It also checks the two replies chosen in the short argument, their even-length deletion masks, the stated strategy, and all partial top rows of odd widths up to 11. The [expected output](Finite-check.json) covers all 208,012 boards inside width 11 and 2,778,446 legal moves. No numerical experiment is used as a Lean hypothesis.

## Related work

The original 2022 paper already proved that the first player can win on a full board and treated heights through three. The two odd-width questions and the partial top row corollary are consequences of a single parity theorem. The claim under review is an exact formula for all odd widths and all truncations, with a more general rule for paired boards. Its pairing is local and differs from the reflection condition discussed in [Alghamdi, section 3](https://zenodo.org/records/25582938/files/alghamdi-gshc-2026.pdf#page=5).

## Contributions and use of AI

- **Semen Melnikov (JoYfanCode)** initiated the investigation, chose the multi-agent strategy, requested formal verification and authorized publication. The citation metadata identifies the organizer of this research software.
- **AI-assisted research.** Eight GPT-6.3 Astra Persistent sessions worked on this game within a four-topic project. AI agents developed the paired-position argument and the replies to unmarked moves. An AI coordinator combined the results, formalized the extension to truncated boards and verified the graph formulation. Further AI-assisted work produced the Review section, the shorter proof, the numerical checks and the release materials. The sessions exchanged ideas.
- **Checks.** Lean verified the formal development. The optional Python program checks finite instances separately. Neither check establishes novelty or replaces a human assessment of the mathematical model.

## Citation

Semen Melnikov (JoYfanCode), *Pyramid Nim on odd widths*, version 1.0.2, research software and proof notes, 30 December 2026. [Versioned release](https://github.com/JoYfanCode/pyramid-nim-lean/releases/tag/v1.0.2). Machine-readable metadata is available in [CITATION.cff](CITATION.cff). Please preserve the contribution statement when describing this work.

## Contact

For correspondence, contact Semen Melnikov at <joyfan2003@gmail.com>. For public corrections, earlier references or questions about the rules, please use [GitHub Issues](https://github.com/JoYfanCode/pyramid-nim-lean/issues).

The release contains [SHA-256 checksums](SHA256SUMS) for its source files and proof note.

Cite v1.0.2 using [10.5281/zenodo.25792333](https://doi.org/10.5281/zenodo.25792333). The [project DOI](https://doi.org/10.5281/zenodo.25792332) resolves to the latest archived version.

## Licenses

Copyright (c) 2026 Semen Melnikov, where applicable.

- The Lean and Python code, scripts and build configuration are covered by the [MIT License](LICENSE).
- The research notes, figures, documentation and any accompanying LaTeX sources are covered by [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([license text](LICENSES/CC-BY-4.0.txt)). Please credit Semen Melnikov as project organizer, link to this repository and the license, and indicate any changes.
- These terms apply to the project's own materials. Third-party works retain their respective licenses.

The software version 1.0.2 adds licenses and updates the citation metadata and checksums. The proofs and PDF files are byte-for-byte identical to those in [version 1.0.1](https://github.com/JoYfanCode/pyramid-nim-lean/releases/tag/v1.0.1). The proof note retains its original date.
