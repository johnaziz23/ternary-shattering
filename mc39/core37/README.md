# MC37 · Remembering the repair

Research draft. Hand proof and local tests, not Lean-verified. Independent
audit needed. No claim of priority.

**Claim.** In a finite simple graph of diameter at most two on n vertices,
if every assignment of three colours to k specified vertices (pins) extends
to a proper 3-colouring, then

    log₂ n ≥ (1/810 − o(1)) k³.

We count graph vertices, not syntactic circuits. We do not construct graphs
attaining this order. All brackets below use the same fixed choice of
common neighbour for a given unordered pair throughout the proof.

## 1. Parameters and the idea

Choose b,t ≥ 1, m ≥ 2, and L such that

    2^L ≥ 2b(m−1)(4^t−1)/3.
    K = m + 2L + 6t + 9 + 3b + 6 ceil(log₂ b).

If k ≥ K then n ≥ 2^{bt(m−1)−1}. The gain over the quadratic argument
is b parallel copies running on **the same pins**. A history chooses t
independent data masks per copy. A schedule supplies t independent control
masks per copy. Only one schedule entry varies in a collision comparison.
Its copy remembers that change by taking the bitwise XOR of its schedule
masks. Every other copy can be silenced regardless of its data. This is
why we need only three private pins per copy, not three per entry.

Write [x,y] for the chosen neighbour. Before using a bracket we must
force x and y equal in colour in one test (not adjacent), and different
in another (not identical). A test assigns pins; all its conclusions
must hold in every extension. In any colouring the output avoids both
inputs; if they differ it is forced to the third colour. A coincident
vertex elsewhere only adds constraints. No assumption that distinct
expressions name distinct vertices is allowed.

## 2. Reading a mask

Read a subset of an ordered list of pins by starting at a seed pin and
bracketing successively with the selected pins. To justify each bracket,
give previous list pins colour 1, the seed 2, and vary the fresh next pin.
A mask is even if it selects an even number. On a constant list any even
mask returns its seed provided that seed differs from the list colour.

At a pivot j colour the list 1 before j, 3 at j, 2 afterwards. For a
mask let P,Q be its selected-count parities to the left and right,
respectively, **both including j**. Use seed 3 for P=0 and 2 for P=1.
Before j the chain has colour 3 if skipping j and 2 if taking j.
Consequently its output is 3 for Q=0 and 1 for Q=1. For two even masks
differing last at j the P bits agree and the Q bits differ. Permute
the palette to obtain either ordered pair of distinct desired outputs
under one prescription. All other masks on that list can still be read
with their own seeds into the same two-colour palette. Two fresh tail
pins steer a known colour to any target: pass through a colour distinct
from both, using the missing colour as the pin at each step.

## 3. Shared core (uncompressed MC30)

Use one m-pin data list, one (L+1)-pin schedule list and one separate
(L+1)-pin memory list. All b copies share these lists and the following
core pins. In each copy take t even data masks followed by the empty
mask at level t+1. Its schedule consists of t even masks on L+1 positions.

Starting at two pins Y₀,S₀, at level i read the data mask from seed x_i
to obtain X_i, and form

    R_i = [[X_i,u_i],v_i],   B_i = [R_i,S_{i−1}],   Y_i = [Y_{i−1},B_i].

For i ≤ t read the schedule mask from seed z_i to obtain T_i, then set

    S_i = [[S_{i−1},h_i],[T_i,k_i]].

The lower-case pins are distinct by role and level but shared across
copies. Total so far: m + 2L + 6t + 7. The order matters: Y_i does not
use schedule entry i.

Legality is checked one expression at a time, never requiring independent
control of different copies. On a constant schedule list each T can take
either other colour. Any single S trajectory can be forced: for desired
new state z use the other two colours as inner outputs, placing one
different from the old state first. Pick T different from the second
output and set h,k accordingly. For the outer equality test make the old
state and T equal, with h,k equal to a different colour. Inner brackets
and data tails have fresh pins. On constant data the tails steer each R
freely. Each B admits both tests by varying R against S. To prescribe
any B choose S and R to be the two remaining colours. Thus we can force
any earlier Y by choosing a sequence with unequal consecutive colours and
the corresponding probes B, then test the next B equal to or different
from that Y. This proves legality by induction.

## 4. Memory and isolation

For copy a read the XOR of all its schedule masks on the memory list
from private seed e_a, obtaining M. The XOR is even. Use private pins
f_a,r_a and two global pins p,q:

    g = [M,f_a],   T = [Y_{t+1},g],   O = [T, [[[T,p],q],r_a]].

For the T bracket hold Y fixed and force any g on a constant memory
list by choosing the seed different from the list colour and target g,
then setting f. All chain steps have fresh pins within this expression.
For the last bracket, three steps can return to T around the three
colours or finish elsewhere, with each step forced.

During a comparison set p=q=r_a=1 throughout. Then O=1 if T differs
from 1, since the three steps swap 2 and 3. If T=1 then O cannot be 1.
Thus:

* With g=1, O=1 regardless of Y, even in a tie.
* With g different from 1 and Y avoiding g, O=1 exactly when Y=1.

For later legality tests we can independently prepare every O as 1 or 2.
Force all Y endpoints to 3 together: constant lists, identical seeds by
level, S constant 2, R constant 3, probes 1, choosing Y₀ for the required
alternation. Use p=q=3. For output 1 use (g,r_a)=(1,1); for 2 use (2,2).
These are simultaneous prescriptions even for unrelated masks.

## 5. Selecting a copy

Use a binary tree with b leaves of height ceil(log₂ b), recursively
splitting as evenly as possible. Share six new pins per depth, distinct
between depths. For children X,Y and pins in order a,b,d,p,q,r (local
names only), compute

    u=[X,a], v=[u,b], i=[Y,p], j=[i,q], l=[j,r],
    U=[v,l], w=[U,d], V=[w,Y], W=[X,U], D=[V,W].

There are **ten** brackets. With pins 111213 the output is X whenever
Y=1. With 221111 it is Y whenever X=1. This includes all tie choices.
For each bracket the table gives pins forcing its inputs equal and
different respectively, assuming X=1,Y=2.

    u  111111 211111      v  231111 111111
    i  111211 111111      j  111131 111111
    l  111112 111111      U  211123 111113
    w  211111 111113      V  211113 112111
    W  211111 111113      D  223111 111113

To check, start with the given X,Y and for each earlier bracket append
each colour other than its two inputs, retaining the previous values.
The table tests the next two inputs on all resulting rows. The same
procedure checks the six routing cases. For legality at any node prepare
all leaves as 1 except one 2 below its right child. Route that leaf
upwards to the child; every off-path subtree passes 1 in either mode.
The node's own pins are free. This proves legality bottom up. In general
any one copy can be routed unchanged to the root when all others report
1. Denote the resulting root **vertex** by D(H,A) for history tuple H
and schedule tuple A. Routing changes colours, never the vertex.

## 6. Why two collisions are impossible on a line

Fix a centre H. For every schedule A where D(H,A)=D(H',A) for some
different history tuple, choose one such opponent. Record a differing
copy a, its last differing data level s ≤ t, the last differing position
j at s, and the opponent's P,Q at j for every earlier level of that copy.
Suppose two such records agree and the schedules differ only at (a,s).
Opponents can be different. The following is **one** assignment of pins
for both equalities, not two unrelated tests.

1. In the data pivot at j permute the colours to give the opponents
   raw 1 and centre raw 3 at s. This works because both opponents
   differ last from the same centre at j, so have the same P,Q there.
   Use tails 2,2 at s, preserving those colours. At every other level
   steer the opponents' raw output to R=1: earlier P,Q agree by record,
   later masks equal the centre's. No earlier centre output is needed.
2. Pivot the schedule list at the last difference of the two masks at s
   to give raw T_s=(3,2). Other levels have identical masks between
   the two schedules and give a common raw value v in {2,3} per level.
   Start S₀=2. Outside s use h=1,k=5−v, preserving either state 2 or 3.
   At s use h=3,k=1, sending the incoming 2 to (3,2). Thus earlier
   opponent probes are 3. Set Y₀ so alternating 1,2 brings the opponents
   to 2 just before s. Their split probe is 3 and their Y_s is 1.
   The centre split probe is 1, so its Y_s, call it Z, avoids 1.
   **Z is the identical vertex across the two schedules**: their centre
   expressions use the same data and only earlier schedule entries.
3. After s the two schedules have constant probes B=2 and B=3,
   respectively, for centre and opponent alike. There is at least one
   such step, thanks to the final empty mask. The two memory checksums
   differ because just one entry changed. Pivot the independent memory
   list to give M=(3,2) and set f_a=1. Hence g=(2,3), precisely B.
   In every idle copy its schedule did not change. Choose its own seed
   to read M in {2,3} under this same pivot and f=5−M to force g=1.
   This works regardless of the opponents' idle histories. Set the guard
   pins to 1 and route a to the root.
4. Within each schedule the two equal root vertices have equal colours.
   Hence the active endpoints agree on whether they are 1. Both avoid
   the same B, so they agree in colour. Were Z the third colour other
   than 1 and B, the centre and opponent would start the suffix opposite
   and stay opposite by alternation. Therefore Z=B. One schedule forces
   Z=2 and the other Z=3, a contradiction.

## 7. Count and cost

For fixed a,s and all other schedule coordinates fixed, a line has 2^L
points. At most (m−1)4^{s−1} can carry the indicated a,s: the last
difference of even masks cannot be the first position. Divide by the
line length and sum over a,s. The colliding fraction for each centre
is at most b(m−1)(4^t−1)/(3·2^L) ≤ 1/2. Averaging over centres gives a
single schedule with at least half the histories having unique roots,
which proves the finite claim. Take t=3h, b=10h, m=30h+1 and minimal L.
Then K=90h+O(log h), exponent 900h³−1. Consecutive K have ratio tending
to one; surplus pins may be ignored. This gives the stated constant.

The proof does **not** search for that schedule. A single named expression
costs O(bt(m+L)) brackets plus polynomial graph lookup. There is also a
polynomial procedure to exhibit a failed prescription on a supplied set
of K pins when n is below the bound, for the displayed h sequence:

Use the first h beating n, ignoring extra pins. For each of 3^K prescriptions
maintain tables of proper partial assignments respecting pins on every
subset of at most 18 vertices. Delete entries until closed under restriction
and extension to every superset of size at most 18 (one-vertex extensions
suffice). Reject on an empty table. This is sound by restriction of actual
colourings. If all prescriptions survive, all the proof still works:
every unary possibility extends locally to each bracket or whole guard
or selector containing it (two inputs, six pins and ten outputs at most).
Their forced colours and exclusions therefore propagate in the tables.
The equality/difference witnesses in the selector table use the whole
selector. In step 4 a forced opponent report either forces 1 or excludes
1 at the common root; routing transfers that restriction backwards to
the centre leaf, then its guard forces the centre endpoint. Going backwards
through the suffix, each intermediate avoids B and its forced successor,
so is forced until Z itself, which avoids 1 and the successor. Both
incompatible restrictions on Z hold in the same unary table. Thus the
count contradicts survival. No global colouring oracle is used.

There are O(3^18 n^18) entries; even repeated naive scans for all
single-step consistency conditions cost polynomial time (e.g. O(n^38)
with indexed tables per prescription for n ≥ 2). Minimal h is
O(1+(log n)^{1/3}), so the trial factor is n^{o(1)} asymptotically.
This is a theoretical cost, not a practical recommendation. It neither
finds the pins nor enumerates the exponentially many histories. Polynomial
here means in graph size, not in k alone for the extractor.

## Replay

Run python3 check37.py with assertions on. This checks local relations,
small collision fragments and growing instances, not actual graphs of
the orders in the bound. In the negative control g stays 2 on the second
schedule: the projected constraints no longer contradict each other.
This is a failure of the proof test, not a graph construction.
