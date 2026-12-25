# Ternary shattering in graphs of diameter two

**The maximum size of a shattered set is Θ(log log n).** The [recursive proof](mc39/README.md) gives the upper bound and formalises the matching construction of [Albert, Brause, Krone and Scheder](https://arxiv.org/pdf/2612.30951#page=13). Both bounds are verified in Lean 4.28.0.

[Lean theorem](mc39/lean/Theorem.lean) · [Verification guide](mc39/VERIFIED.md) · [Kernel replay and axioms](mc39/lean.log)

To replay the new proof from the repository root, run `sh mc39/check-lean.sh`. The PDF and scripts below describe the earlier, weaker bound.

## Earlier preprint

### A sublogarithmic bound on ternary shattering in graphs of diameter two

**John Aziz · Research preprint** · [Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Take a network in which any two vertices are at most two steps apart. Pick some vertices and colour them however you like with three colours. Can you *always* finish colouring the network so that neighbours have different colours? If yes, the chosen set is called **shattered**.

## How large can a shattered set be?

[Albert, Brause, Krone and Scheder, Section 5](https://arxiv.org/pdf/2612.30951#page=14) ask for the best bounds. Their upper bound is log₂(n + 1) for a graph on n vertices. This preprint proves an upper bound of **O((log n)^(2/3))**. The matching lower bound is not established here.

More precisely, if k vertices are shattered, the [Lean 4 theorem](lean/Sharp.lean) gives

$$
\log_2 n \geq \left(\frac{2}{3\sqrt{3\alpha/2}}-o(1)\right)k^{3/2},
\qquad \alpha=1+\frac{\log_2 77}{9}.
$$

The coefficient is approximately 0.41794. An elementary version without the finite table gives 0.38490. For a supplied set above the paper's explicit threshold, the construction finds a forbidden colouring in polynomial time. The paper discusses the consequence for list three-colouring using [Whittington's domain reduction](https://arxiv.org/abs/2612.35129).

## Replaying the theorem in Lean 4

With Lean 4.28.0, run from the repository root:

```sh
./check-lean.sh
```

The script builds all modules in a fresh temporary directory. It needs only Lean's standard distribution. It rejects warnings and checks the axiom lists for the main results. [Replay log](lean/replay.log): only `propext`, `Classical.choice` and `Quot.sound` occur in the final results. There is no Python step in the proof.

### What the final statement means

[Stack.sharp](lean/Sharp.lean) uses integer powers to avoid rounding the coefficient. For **every** positive rational $c/d$ satisfying

$$2^{27c}77^{3c}<2^{8d},$$

there is a threshold beyond which any shattered set of size $k$ in an $n$-vertex graph of diameter at most two gives an integer $w$ with

$$2^w\le n,\qquad ck^3\le dw^2.$$

Taking base-two logs in the hypothesis gives $c/d<8/(27+3\log_2 77)$, the square of the coefficient above. Since $w\le\log_2 n$, taking rationals arbitrarily close from below gives the stated asymptotic. Lean checks the quantified integer statement; this translation to real logarithms is explanatory.

### Proof map

- [Graph](lean/Graph.lean) defines diameter, shattering and stable colour lists. Every proper extension gives stable lists. [Layer](lean/Layer.lean) and [Stack](lean/Stack.lean) build the common-neighbour chains.
- [Collision](lean/Collision.lean) proves that two compatible collisions leave a vertex with no surviving colour. [Record](lean/Record.lean) uses the [kernel-checked 77-class partition](lean/Certificate.lean) to program the earlier levels.
- [Orbit](lean/Orbit.lean), [Deck](lean/Deck.lean) and [Count](lean/Count.lean) count schedules and histories. [Finite](lean/Finite.lean) proves $2^{mr}\le 2n$ under the stack budget and, if that inequality fails, the existence of an assignment with no stable lists. Lean's $m$ counts independent bits, one less than the paper's mask length.
- [Rate](lean/Rate.lean), [Main](lean/Main.lean) and [Sharp](lean/Sharp.lean) choose parameters and prove the bound for every sufficiently large $k$, not just a subsequence.

### Finding a forbidden assignment

[Stack.extraction](lean/Extract.lean) verifies an executable alternative to the paper's extractor. It searches the assignments on the selected terminals, deleting colours for at most $3n$ rounds per assignment. Lean proves that the test rejects exactly when no stable lists exist. [Triangle tests](lean/Example.lean) exercise both outcomes.

[Stack.sharpSearch](lean/Sharp.lean) proves success with at most $n^2$ candidate assignments when $z=\lfloor\log_2 n\rfloor$, $k_0\le k\le z$ and $dz^2<ck^3$. For large $n$ one can always trim a larger set to $z$ terminals since $z>d/c$ suffices for the strict inequality at $k=z$. Extra terminals can then be coloured arbitrarily. The $n^2$ count is **not** a running time: each round filters at most $3n$ entries, scanning pins, neighbours and a finite colour table.

The formalisation does not certify the Python implementation, the paper's faster extraction time estimate, the separate limitation on the record rule or the downstream list-colouring application.

## Reproduce the finite checks

From the repository root with Python 3.11 or later, assertions enabled:

```sh
python3 independent.py
python3 verify.py
shasum -a 256 -c SHA256SUMS
```

[Expected output](results.txt). On Linux you can use sha256sum in place of shasum -a 256. No third-party packages are needed for these checks.

- [independent.py](independent.py) checks the [77 classes](pack9.txt), all 3,990 ordered within-class pairs, pivot uniqueness and the two-level obstruction without importing the extractor.
- [verify.py](verify.py) tests the [extractor](stack.py) and propagation witnesses. Its negative control separates two copies of a shared vertex. The same prescription then stops producing a contradiction by propagation.
- The large-depth tests use local fragments, not complete graphs of exponential size. The finite checks alone do not prove the asymptotic theorem.

Developed with assistance from OpenAI's ChatGPT. This preprint has not been peer reviewed. Corrections and counterexamples are welcome via GitHub issues.
