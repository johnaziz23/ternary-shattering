# MC39 · Two reports and an iterated address

The recursive bound (eight children per layer) and matching asymptotic
order are verified in Lean 4.28.0. Run `sh check-lean.sh` with lean and
leanchecker on PATH. See [verification](VERIFIED.md), [theorem statements](lean/Theorem.lean)
and [fresh replay](lean.log). The proof is self-contained; Deck.lean
reuses finite counting helpers from MC30. No Python or external theorem
is assumed. Section 6's extraction algorithm and running time are hand
arguments, not Lean claims. The optional pair.md route via MC37 is
separate and not formalised. No claim of independent peer review or priority.

**Problem.** In a finite simple diameter-at-most-two graph, call k
specified vertices shattered if every assignment from {1,2,3} to those
vertices extends to a proper 3-colouring of the graph. Write n for the
number of vertices. Albert, Brause, Krone and Scheder, [Theorem 4.1 and
Section 5](https://arxiv.org/pdf/2612.30951), give examples with at most
3^(3^k) vertices and ask for the best bounds.

**Claim.** If k ≥ 2 + 44d, then

    n^(2^d) ≥ 2^(8^d),    so    n ≥ 2^(4^d).

Consequently k < 46 + 22 log₂ log₂ n for n ≥ 2. With the cited
construction, the maximum shattered size over graphs of order at most n
is Θ(log log n). The constants are not claimed optimal.

The trick is to store an arbitrary bit string as an ordered tuple of
vertices. An address is a test on the pins, not a change in the tuple.
One level selects among eight inputs but uses two output vertices.
Iterating multiplies the cost by two and the number of bits by eight.
The proof charges both factors.

## 1. Legal brackets

Call the shattered vertices pins. Before writing [A,B], exhibit pin
tests forcing A and B to have the same colour in one test and different
colours in another. The first excludes adjacency, the second identity.
Thus they have a common neighbour by diameter. Choose one deterministically,
say the least labelled one, and keep it for all prescriptions. The colour
of [A,B] avoids both colours. For distinct colours it is the third;
on a tie allow either remaining colour. A reused vertex always has the
same colour within one colouring.

The arguments below apply to every extension of the relevant prescription.
If two differently named wires coincide, this can only reduce the possible
colourings; no new independence is assumed. Fresh pins mean distinct
members of the designated list, not a claim that no earlier bracket
ever chose one of them. When later pins are varied, earlier conclusions
hold for every assignment to those pins. Each legality witness is for one
bracket, not a requirement to establish every witness simultaneously.

## 2. Split a report

Use the following five brackets, with four control pins g,p,q,r:

    T = [X,g],   U = [T,p],   V = [U,q],   W = [V,r],   H = [T,W].

For legality it suffices that X can be forced to 3 by earlier pins.
The first four brackets use a new pin at the step in question. For
the last, force T=2 with g=1. Then force a three-step walk from 2 back
to 2, or from 2 to a different colour, choosing the missing colour for
each step. For example the walks 2,1,3,2 and 2,1,2,1 work.

For calibration, if X=3 and p=q=3, using (g,r)=(1,1) forces H=1
and using (2,2) forces H=2. These are not the reading settings.

For reading, p=q=r=1. If T differs from 1 the three steps swap 2 and 3,
forcing H=1. If T=1 then H cannot be 1. Therefore g=1 silences any X.
Use two copies with g=2 and g=3 on the SAME input X:

    X       first H       second H
    1          1             1
    2       1,2 or 3        2 or 3
    3        2 or 3        1,2 or 3

Thus the pair is all 1 exactly when X=1. Neither individual report
works: on X=g a tie can make that report 1. The predicate "both 1"
on two colours a,b is (1−(a−1)²)(1−(b−1)²) over F₃. This is a joint
degree-four test, not a single quadratic observation.

## 3. Route one unsilenced report

Here is the full fixed selector used in MC37. With children X,Y and
six pins a,b,d,p,q,r, compute in order

    u=[X,a], v=[u,b], i=[Y,p], j=[i,q], l=[j,r],
    U=[v,l], w=[U,d], V=[w,Y], W=[X,U], D=[V,W].

With pins 111213 in that order, D=X whenever Y=1. With 221111,
D=Y whenever X=1. This includes both children 1. For legality the
following pins force equal and different inputs to each listed gate,
given X=1 and Y=2:

    u  111111 211111      v  231111 111111
    i  111211 111111      j  111131 111111
    l  111112 111111      U  211123 111113
    w  211111 111113      V  211113 112111
    W  211111 111113      D  223111 111113

Finite check: assign each preceding gate a colour in {1,2,3}, discard
tuples violating any of the two inequalities per gate, then check the
next input pair on every remaining tuple. For routing use all ten gates
and inspect D. The included audit.py does exactly this, using a single
variable per gate and the witness table above. No graph search is needed.

Use a balanced binary selector tree on b leaves, splitting sizes as
evenly as possible. Use six pins per depth, not per node. If all but
leaf j are 1, set the switches along its path to pass that leaf. All
off-path subtrees return 1 under either reading setting by induction.
For a node's legality, prepare all leaves as 1 except a leaf under its
right child prepared as 2; use lower depths to route it. The node's
own pins are free. This proves legality from the bottom up provided
the leaves admit those calibration settings.

## 4. One shared layer

At this layer there are many blocks. In each block are b child tuples
of the same length w. For each coordinate separately use two guard
arrays (one for each report), each taking the b corresponding input
vertices, followed by one selector tree per array. The output tuple
has length 2w. Keep the coordinate order fixed, writing the two reports
for each old coordinate consecutively.

The following are ALL the new pins, shared across every block and
coordinate at this layer:

* two address pins per child index, one g for each report;
* one r per child index, shared between reports;
* a common p and q;
* six selector pins per depth, shared between both trees.

Thus the count is C(b)=3b+2+6 ceil(log₂ b). Use disjoint pin lists
for different layers.

Calibration invariant: there is one prescription forcing all input
vertices of the layer to 3 at once. This holds at the bottom by giving
both data pins 3. Section 2 now permits the leaf patterns for every
selector legality test: for one chosen tree set p=q=3, and use g=r=1
or g=r=2 by child index. What the other trees do is immaterial.
To propagate the invariant, set p=q=3 and all g=r=1, and use the
reading switches to obtain all 1 throughout the outputs. Permute the
entire palette of this prescription to obtain all 3. The graph and
bracket choices do not change under colour permutation. This completes
the legality induction.

For reading index j, take all p,q,r equal to 1. At j set the two g pins
to 2 and 3 respectively. Elsewhere set both to 1. Route j in both trees.
In every colouring, the output tuple is all 1 if and only if child j's
tuple is all 1. Every other child can have arbitrary colours. In particular,
this statement is about one actual tuple at a time, NOT the Cartesian
product of its separate possible colours.

## 5. Injection, not a search for an encoding

Use two distinct pins P₀,P₁. For every binary word of length b^d, put
the pin P₀ or P₁ at each leaf according to its bit. The leaves are not
new vertices. Combine consecutive blocks of b by Section 4, d times.
Each word now names an ordered tuple of 2^d graph vertices, repetitions
allowed. All words use the same 2+d C(b) pins. No address was used to
choose a bracket.

Given any differing position of two words, set P₀=1, P₁=2 and read its
base-b digits, least significant first from the bottom. Shattering gives
one colouring extending this assignment. In that SAME colouring, one
root tuple is all 1 and the other is not, by Section 4. The ordered
tuples are therefore different. Even if individual entries coincide
between words, the counting bound is

    2^(b^d) ≤ n^(2^d),     log₂ n ≥ (b/2)^d.

With b=8, C=44. Take d=floor((k−2)/44) for k≥2. The logarithmic
inequality in the claim follows. The cited converse also follows by
taking all functions from ternary k-vectors to three colours as vertices,
joining functions differing everywhere. Two distinct nonadjacent functions
have a pointwise common alternative, and evaluation at any vector properly
colours the graph, with coordinate projections as the shattered set.

## 6. Polynomial accounting

The tuple length cannot be discarded in the count. Nor is constructing
one arbitrary word polynomial in d alone. A named word with N=b^d bits
uses at most sum over i=1,...,d of

    b^(d−i) · 2^(i−1) · (10b + 20(b−1))

brackets, hence O(N) for b=8. Common neighbours can be precomputed in
O(n³) time. The argument never loops over all 2^N words.

Here is a polynomial extraction procedure on a graph with supplied pins
when the displayed finite bound is violated. Use the smallest d≥1 with
4^d > log₂ n. Then 8^d = O((1+log n)^(3/2)) and 3^(2+44d) is polynomial
in 1+log n. Compare integers directly. Ignore surplus pins.

For each prescription, tabulate proper partial colourings respecting
it on all subsets of ≤18 vertices. Delete until closed under restriction
and extension by any one vertex within that size cap; reject the
prescription if a table empties. Global colourings survive. Conversely
suppose all trials survive. Every remaining unary value extends locally
to a whole selector (≤18 vertices) or guard (≤10). This gives the same
legality and calibration inferences as above. For palette symmetry use
the largest closed tables, obtained from full tables by deletion to a
fixed point. The reading inference needed is only:

* A selected child forced all 1 forces all output coordinates 1.
* If all output coordinates are forced 1, the selected child is forced
  all 1. In each tree, forced 1 travels down the selected path because
  the off-path reports are forced 1 and the selector copies the selected
  input. Then both guards are forced 1. The first excludes child colour
  3, and the second excludes 2, in the same unary table.

If two words had identical tuples, the first implication propagates up
from the zero bit and the second propagates down to the one bit, forcing
P₁=1 despite P₁=2. Thus the injection would hold even under survival,
a contradiction. There is no search for a global colouring, nor for a
colliding pair of words. With indexed tables O(n^38) elementary table
operations per trial is a loose bound (O(n^18) entries, O(n) checks per
entry per sweep, at least one deletion per nonfinal sweep). This is a
theoretical polynomial in graph size, not an efficient implementation.
It does not discover the pins.

## 7. Checks and limitations

Run python3 audit.py with assertions enabled. See replay.txt. It checks
the two gadgets by direct assignment, small address trials and larger
compositions. On input (2,1,1,1) selecting the first bit at depth two,
each of four output positions separately admits 1 in the relaxed circuit,
but at least one must differ from 1 jointly. The first, marginal-only
check therefore failed. The corrected check keeps the shared parent
colour when combining child costs; on four inputs it also enumerates
the full joint outcomes independently of that recurrence. Growth tests
are on symbolic networks, not actual graphs of the claimed orders.
The finite selector check is part of the proof; the growth samples are not.
