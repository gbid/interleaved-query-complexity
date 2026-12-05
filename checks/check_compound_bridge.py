"""Exact minimization over all full-feedback sequential first-probe choices."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

c, a, b = F(6,16), F(9,16), F(1,16)
d = F(3,16)
h = c+2*d


def tail(n, p, k):
    return sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(min(n,k)+1))


def adaptive_minimum(n,m,early,late):
    @lru_cache(None)
    def recurse(t, na, nb, first, second):
        if first > early or second > late:
            return 0
        if t == n:
            return c**(n-na-nb)*(a**na*b**nb+b**na*a**nb)/2
        stay = recurse(t+1,na,nb,first,second)
        x, y = first+(t<m), second+(t>=m)
        predict_a = recurse(t+1,na+1,nb,x,y)+recurse(t+1,na,nb+1,first,second)
        predict_b = recurse(t+1,na+1,nb,first,second)+recurse(t+1,na,nb+1,x,y)
        return stay+min(predict_a,predict_b)
    return recurse(0,0,0,0,0)


def main():
    count = 0
    for n in range(1,7):
        for m in range(n+1):
            for j in range(m+1):
                for k in range(n-m+1):
                    optimum = adaptive_minimum(n,m,j,k)
                    lower = h**m*tail(m,d/h,j)*tail(n-m,a,k)/2
                    assert optimum >= lower
                    count += 1
    print(f"{count} exact two-phase lower bounds against optimal full-feedback policies")


if __name__ == "__main__":
    main()
