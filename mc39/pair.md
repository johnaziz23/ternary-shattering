# MC39 · Exactly two output vertices

This optional argument uses the included MC37 proof. It is not needed
for the stronger asymptotic result in README.md.

Use b columns, each containing a full MC37 instance with b rows and
t data levels. Share every MC37 pin between columns, including the
memory seed and tail at a given row index. Each cell has its own history
and schedule entries; those are masks specifying wiring, not extra pins.
Denote the b column roots by X₁,...,X_b. They can all be forced to 3
together: use the all-1 calibration of the MC37 guards with g=r=1,
p=q=3 and endpoints 3, route all-1 leaves, then permute colours.

Apply exactly one MC39 layer to the b roots. The resulting ordered
pair is all 1 if and only if the selected column root is 1, **even if
all other columns are completely uncontrolled**. Total pins:

    K=m+2L+6t+9+3b+6 ceil(log₂ b) + 3b+2+6 ceil(log₂ b).

Fix a centre history matrix. For every schedule with a pair collision,
record the differing column, then the row, level, position and earlier
parities of MC37 §6 in that column. On a line varying only the recorded
entry, two equal records are impossible: use exactly the MC37 common
prescription for the indicated column and the MC39 reading settings
selecting that column. The two opponents may be different. Inside each
schedule, identical ordered pairs imply agreement on whether the chosen
column root is 1. That alone implies agreement of the active endpoints
on whether they are 1. Since the endpoints also avoid the same probe,
they agree in colour. Thus the same centre split vertex would be forced
to two different colours, as in MC37. The prescriptions need not control
any root in a different column. In particular there is NO demand that
the same row memory seed read unrelated idle-column masks correctly.

The recorded column increases the union bound by a factor b. Taking

    2^L ≥ 2 b² (m−1)(4^t−1)/3

therefore makes the collision fraction at most half. For some schedule
at least half the histories have unique ordered pairs, whence

    n² ≥ 2^{b²t(m−1)−1}.

Set t=3h, b=10h, m=30h+1, L minimal. Then K=120h+O(log h) and
log₂ n ≥ 4500h⁴−1/2, giving (1/46080−o(1))k⁴ with surplus pins ignored.
A named expression costs O(b²t(m+L)) brackets. The proof counts pairs
and never enumerates them to discover a schedule.

For the local-table version use the same 18-vertex tests as in README.md.
For either schedule, if the opponent's column root is forced 1, both
reports are forced 1, forcing the centre column root to 1. If the opponent's
column root excludes 1, a possible 1 at the centre column root must also
be excluded. To justify the latter implication with local tables rather
than global colourings, use one additional persistent vertex: increase
the cap to 19, condition on that proposed centre value, and restrict all
tables containing the vertex to that value. Projecting away the vertex
gives nonempty closed tables of width 18 on the other vertices, with the
conditioned vertex treated as a fixed constant. The forward and backward
rules then contradict the opponent's exclusion. Thus the same argument
works in width 19 (or just use the independent main theorem for the
asymptotic extractor).
