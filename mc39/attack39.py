"""Adversarial cross-checks. Not used by Lean."""
from audit import C, layer, product, route, report, brute2, run

def main():
    trials=0
    for v in product(C,repeat=8):
        for j in range(8):
            left,right=layer([(x,) for x in v],j)
            assert all(((l,r)==(1,1))==(v[j]==1) for l,r in product(left,right))
            trials+=1
    print("eight children, ternary words x addresses:",trials)
    for g in (2,3):
        # remaining rail alone falsely accepts an input matching its tag
        assert 1 in report(g,g)
        print("lone tag",g,"falsely accepts",g)
    for side in (0,1):
        v=(2,1) if side==0 else (1,2)
        assert route(*v,side)=={2}
        assert route(*v,1-side)!={2}
        print("wrong direction",side,"breaks identity on",v)
    aliases=0
    for v in product(C,repeat=4):
        for j in range(4):
            lo,hi=brute2(v,j)
            assert (hi==0 if v[j]==1 else lo>0)
            if lo and all(1 in s for s in run(v,j,2)):aliases+=1
    print("false all-1 possibilities from splitting correlated histories:",aliases,"of 324")
    assert aliases>0

if __name__=="__main__":
    assert __debug__
    main()
