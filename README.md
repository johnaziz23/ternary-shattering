# A sublogarithmic bound on ternary shattering in graphs of diameter two

**John Aziz · Research preprint** · [Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Take a network in which any two vertices are at most two steps apart. Pick some vertices and colour them however you like with three colours. Can you *always* finish colouring the network so that neighbours have different colours? If yes, the chosen set is called **shattered**.

## How large can a shattered set be?

[Albert, Brause, Krone and Scheder, Section 5](https://arxiv.org/pdf/2612.30951#page=14) ask for the best bounds. Their upper bound is log₂(n + 1) for a graph on n vertices. This preprint proposes an upper bound of **O((log n)^(2/3))**. The matching lower bound is not established here.

More precisely, if k vertices are shattered, the proposed theorem is

$$
\log_2 n \geq \left(\frac{2}{3\sqrt{3\alpha/2}}-o(1)\right)k^{3/2},
\qquad \alpha=1+\frac{\log_2 77}{9}.
$$

The coefficient is approximately 0.41794. An elementary version without the finite table gives 0.38490. For a supplied set above the paper's explicit threshold, the construction finds a forbidden colouring in polynomial time. The paper discusses the consequence for list three-colouring using [Whittington's domain reduction](https://arxiv.org/abs/2612.35129).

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

## What Lean 4 verifies

[Shattering.certificate](lean/Certificate.lean) verifies **the finite nine-bit compression certificate**, not the whole graph theorem. Lean checks that the 77 classes together contain each integer from 0 through 511 once, and that every one of the 3,990 ordered pairs within a class has a legal nine-step witness from (2,2) back to (2,2). This is the finite computation used to improve the leading coefficient. The graph construction, collision argument, counting and asymptotic bounds remain pen-and-paper proofs.

Run with Lean 4.28.0 from this directory:

```sh
lean lean/Certificate.lean
```

No Mathlib, Python, or external certificate files are needed for that command. The proof uses kernel reduction. [Axiom check](lean/final.log): propext and Quot.sound. To check that the embedded data reproduce the supplied partition and witness generator, run:

```sh
python3 lean/Generate.py
git diff --exit-code -- lean/Certificate.lean
```
