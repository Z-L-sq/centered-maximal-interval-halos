"""Independent rational-radius verification of the extremal examples.
Uses the endpoint algorithm of check_intervals.py, not the upper-bound program.
"""
from fractions import Fraction as F
from check_intervals import direct, length

def verify(masses,gaps,target):
    assert len(gaps)==len(masses)-1 and min(masses)>0
    c=F(0)
    black=[]
    for i,a in enumerate(masses):
        if i:
            c+=gaps[i-1]+(masses[i-1]+a)/2
        black.append((c,c+a))
        c+=a
    marked=direct(black,F(1,3))
    assert len(marked)==1 and length(marked)==target*length(black)
    assert marked==[(-masses[0]/2,c+masses[-1]/2)]

def split(a,u):
    p,q=3*a[-1]/5,2*a[-1]/5
    return a[:-1]+[p,q],u+[p]

def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for masses,twice,ratio in [
            ([1],[],F(2)),
            ([1,1],[3],F(11,4)),
            ([4,6,10],[12,30],F(61,20)),
            ([3,3,7,7],[9,18,21],F(16,5))]:
        verify(list(map(F,masses)),[F(i,2) for i in twice],ratio)
    seed=list(map(F,[3,3,7,3,3]))
    gaps=[F(i,2) for i in [9,18,18,9]]
    ratios=[]
    for l in range(6):
        a,u=seed,gaps
        for _ in range(l):
            a,u=split(a[::-1],u[::-1])
            a,u=a[::-1],u[::-1]
        for r in range(6):
            target=(71-3*F(2,5)**l-3*F(2,5)**r)/19
            verify(a,u,target)
            if r in (l,l+1) and l+r<=4:ratios.append(target)
            a,u=split(a,u)
    assert ratios==[F(65,19),F(334,95),F(343,95),F(1733,475),F(1751,475)]
    print("One to nine intervals and 36 split configurations passed the direct radius test.")
    for j in range(101):
        b=F(200+j,900)
        a=F(1,3)-b/2
        c=F(2,3)-b/2
        g,h=F(2,3)-b+a+b,F(2,3)+b+b+c
        A=[(0,a),(a+g,a+g+b),(a+b+g+h,1+g+h)]
        H=direct(A,F(1,4))
        assert length(A)==1 and len(H)==1 and length(H)==F(13,3)
    print("All 101 positions in the one-quarter family passed exact arithmetic.")
    for j in range(301):
        e=F(j,1300)
        A=[(0,4+8*e/3),(15+5*e,21-e),(44-22*e/3,54-4*e)]
        H=direct(A,F(1,3))
        ends=[z for q in A for z in q]
        flip=[ends[-1]-z for z in reversed(ends)]
        norm=lambda row:sum(abs(z-t) for z,t in zip(row,[0,4,15,21,44,54]))
        assert length(A)==20 and len(H)==1 and length(H)==61-e
        assert min(norm(ends),norm(flip))==20*e
    print("All 301 stability examples passed exact arithmetic, including both orientations.")

if __name__=='__main__':
    main()
