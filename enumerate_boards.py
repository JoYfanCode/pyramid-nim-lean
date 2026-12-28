"""Finite audit of the graph rule, the parity theorem and the short two-reply proof.
Run with Python 3.10+ and no third-party packages. Width 11 includes all smaller
widths. The proof in Lean does not rely on this experiment.
"""
from functools import lru_cache
from math import comb
from itertools import combinations
import json


def audit(n=11):
    chips=[(i,j) for i in range(1,n+1) for j in range(i,n+1)]
    pos={c:x for x,c in enumerate(chips)}
    def bit(i,j):
        return 1<<pos[(i,j)] if (i,j) in pos else 0
    def members(mask):
        while mask:
            z=mask & -mask
            yield z.bit_length()-1
            mask-=z
    parents=[bit(i-1,j)|bit(i,j+1) for i,j in chips]
    children=[bit(i+1,j)|bit(i,j-1) if i<j else 0 for i,j in chips]
    up=[sum(bit(u,v) for u,v in chips if u<=i<=j<=v) for i,j in chips]
    pairs=[]
    mate={}
    for i,j in chips:
        if i%2==1 and j%2==0:
            h,d=pos[i,j],pos[i+1,j+1]
            pairs.append((1<<h,1<<d))
            mate[h]=d
            mate[d]=h
    odd=sum(bit(i,j) for i,j in chips if (j-i)%2==0)
    full=(1<<len(chips))-1
    even=full^odd
    def paths(p):
        valid=set()
        def visit(end,taken):
            valid.add(taken)
            for x in members(p & children[end]):
                if parents[x] & p & ~taken == 0:
                    visit(x,taken|(1<<x))
        top=0
        for x in members(p):
            if parents[x]&p==0:
                visit(x,1<<x)
                top|=1<<x
        return valid,top
    def paired(p):
        return all(bool(p&a)==bool(p&b) for a,b in pairs)
    def legal(p,x):
        return bool(p&(1<<x)) and (parents[x]&p).bit_count()<=1
    def marks(p):
        return sum(parents[x]&p==0 for x in members(p&odd))
    stats=dict(width=n,boards=0,path_moves=0,paired=0,marked_moves=0,
               other_moves=0,partial_top_selections=0)
    def two_replies(p,x):
        h=x if x in mate else (parents[x]&p).bit_length()-1
        d=mate[h]
        i,j=chips[h]
        a,b=chips[d]
        e=pos[max(i,a),min(j,b)]
        q=p & ~up[x]
        assert legal(q,d) and legal(q,e)
        left,right=q & ~up[d],q & ~up[e]
        assert paired(left) and paired(right)
        assert ((p^left)&even)==((p^right)&even)==(p&even&up[e])
        assert (left^right)==(1<<e) and legal(left,e) and not (parents[e]&left)
        assert left & ~up[e]==right
        assert {grundy(left),grundy(right)}=={0,1}
        assert grundy(q)>=2
        assert grundy(left if marks(left)%2==0 else right)==0
    @lru_cache(maxsize=None)
    def grundy(p):
        actual,top=paths(p)
        intervals={p & up[x] for x in members(p) if legal(p,x)}
        assert actual==intervals
        options={grundy(p^z) for z in actual}
        g=0
        while g in options:
            g+=1
        stats['boards']+=1
        stats['path_moves']+=len(actual)
        if paired(p):
            stats['paired']+=1
            marked=top&odd
            assert g==marked.bit_count()%2
            for x in members(p):
                if not legal(p,x):
                    continue
                q=p&~up[x]
                if marked&(1<<x):
                    assert paired(q) and (p^q)==1<<x and grundy(q)==1-g
                    stats['marked_moves']+=1
                else:
                    two_replies(p,x)
                    stats['other_moves']+=1
        return g
    assert grundy(full)==1
    assert stats['boards']==comb(2*(n+1),n+1)//(n+2)
    for width in range(1,n+1,2):
        board=sum(bit(i,j) for i,j in chips if j<=width)
        assert [chips[x] for x in members(board) if legal(board,x) and
                grundy(board&~up[x])==0]==[(1,width)]
        for r in range((width+1)//2):
            low=sum(bit(i,j) for i,j in chips if j<=width and j-i+1<=2*r)
            row=[pos[i,i+2*r] for i in range(1,width-2*r+1)]
            for k in range(len(row)+1):
                for selected in combinations(row,k):
                    p=low | sum(1<<x for x in selected)
                    assert paired(p) and grundy(p)==k%2
                    wins={x for x in members(p) if legal(p,x) and grundy(p&~up[x])==0}
                    assert wins==(set(selected) if k%2 else set())
                    stats['partial_top_selections']+=1
    grundy.cache_clear()
    return stats


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    print(json.dumps(audit(),indent=2))
