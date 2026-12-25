# MC39 | What the kernel checked

This package concerns ternary shattering by proper 3-colourings of
finite undirected graphs of diameter at most two. The pins are fixed
vertices; every function from those pins to the three colours must
extend to the whole graph. Lean uses 0,1,2 for the note's 1,2,3.

## Exact statements

Open lean/Theorem.lean. Variables n, k, d are natural numbers.

* MC.recursiveBound: if k ≥ 2+44d and k pins are shattered in a graph
  on n vertices, then 2^(8^d) ≤ n^(2^d) and 2^(4^d) ≤ n.
* MC.upper: when n ≥ 2, k < 46 + 22 L, where
  L = floor(log₂(floor(log₂ n))).
* MC.converse: if n ≥ 3^(3^k), there exists such a simple graph on
  exactly n vertices with k shattered pins. This is a formalisation
  of the known construction, not a new lower bound.
* MC.sandwich: for every n ≥ 4, floor((L−1)/2) is achievable and every
  achievable k is strictly below 46+22 L. These explicit inequalities
  give order Θ(log log n). No real-valued asymptotic library is needed.

MC.Graph has symmetric adjacency and a common neighbour for distinct
nonadjacent vertices. MC.Achievable explicitly excludes loops. Even in
the upper theorem, where this is unnecessary, a proper colouring precludes
loops. MC.Shattered does not require pin injectivity separately: two
distinct indices can be assigned different colours, so cannot denote
the same vertex.

## Proof dependencies

Base: legality from two prescriptions, and prefix tests that remain
valid under any assignment to later pins. Gates: all finite constraints
by kernel reduction. Tree: one binary merge using six fresh pins shared
by every coordinate. Layer: split using 26 pins, merge three times,
and re-establish simultaneous calibration by permuting the palette.
Recursive: separate distinct words in a common colouring, then count
ordered tuples, not individual vertex names. Deck: finite counting.
Theorem: graph bounds, converse, and sandwich.

## Reproduce

With Lean 4.28.0 installed, run `sh check-lean.sh` from this directory.
It builds in a new temporary directory, checks the four axiom lists,
then runs `leanchecker --fresh -v Theorem`. The only reported axioms
are propext, Classical.choice, Quot.sound. No mathlib, generated object
files or Python results are required. lean/generate.py is the optional
source generator for Gates.lean, not a trusted verifier.

Optional stress tests: run `python3 audit.py` and `python3 attack39.py`
with assertions on. The negative controls deliberately break the scheme.
In 216 of 324 depth-two tests each position separately permits 1 but no
simultaneous all-1 report exists in the relaxed local circuit. This
is why the proof quantifies over a single colouring. These experiments
are not claims about observed graphs of double-exponential size.

The formal result concerns the graph theorem, not the separate extraction
algorithm or its complexity, the MC37-dependent pair refinement, or
bibliographic priority. The earlier MC39.zip is the pre-formalisation draft.
