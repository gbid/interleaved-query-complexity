"""Audit the frontier certificate directly on the 16 raw atoms and all subset transcripts."""
from decimal import Decimal as D, localcontext
from itertools import product
from json import loads
from pathlib import Path


def main():
    source = Path(__file__).with_name("full_simplex_tilt.json")
    nodes = loads(source.read_text())
    atom = [[(6919,1381,319)[int(i>=2)+int(j>=2)] for j in range(4)] for i in range(4)]
    options = [tuple(i for i in range(4) if mask & (1<<i)) for mask in range(1,16)]
    def counts(s):
        return (sum(i<2 for i in s),sum(i>=2 for i in s))
    W,K = [],[]
    cases = 0
    with localcontext() as ctx:
        ctx.prec = 70
        for n,(state,actions) in enumerate(nodes):
            target = tuple(map(tuple,state))
            raw = [(u,v) for u,v in product(options,repeat=2) if (counts(u),counts(v))==target]
            bound = {}
            for u,v in raw:
                nom = sum(atom[i][j] for i,j in product(u,v))
                for side,ss in enumerate((u,v)):
                    if len({0 if sym<2 else sym-1 for sym in ss}) == 1:
                        continue
                    for sym in ss:
                        index=0 if target[0]==target[1] else side
                        key=(index,int(sym>=2))
                        act=[a for a in actions if tuple(a[:2])==key]
                        assert len(act)==1
                        _,_,weight,poss,negs=act[0]
                        assert 0 <= poss < n and 0 <= negs < n
                        pm=sum(atom[i][j] for i,j in product(u,v) if (i,j)[side]==sym)
                        q=D(weight)/10**8
                        p=D(pm)/nom
                        y,no=[u,v],[u,v]
                        y[side]=(sym,)
                        no[side]=tuple(i for i in ss if i!=sym)
                        assert sorted(map(counts,y))==list(map(tuple,nodes[poss][0]))
                        assert sorted(map(counts,no))==list(map(tuple,nodes[negs][0]))
                        kval=q*(q/p).ln()+(1-q)*((1-q)/(1-p)).ln()+q*K[poss]+(1-q)*K[negs]
                        wval=1+q*W[poss]+(1-q)*W[negs]
                        if key in bound:
                            assert bound[key]==(wval,kval)
                        bound[key]=(wval,kval)
                        cases+=1
            assert len(bound)==len(actions)
            W.append(min((u for u,_ in bound.values()),default=D(0)))
            K.append(max((v for _,v in bound.values()),default=D(0)))
        assert W[-1]>D('3.9724515253') and K[-1]<D('0.0976031352')
        print(f'{cases} raw-subset probe transitions; W={W[-1]:.12f}, K={K[-1]:.12f}')
if __name__=="__main__":
    main()
