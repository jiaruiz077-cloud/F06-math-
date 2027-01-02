"""Integer recurrence for all 2 <= d <= n/2, n <= 150. A diagnostic for section 7."""
import json

def row(d,e,i):
    D=d*e
    b=[(d-j)*(e-j) for j in range(d)]
    t=[1,D-i*(d+e-i+1)]
    for j in range(1,d):
        v=(t[1]-D+b[j]+j*j)*t[-1]-b[j-1]*t[-2]
        q,m=divmod(v,(j+1)**2)
        if m:
            raise ArithmeticError((d,e,i,j))
        t.append(q)
    return t
def main():
    total=entries=wins=ties=0
    exceptions=[]
    for n in range(4,151):
        for d in range(2,n//2+1):
            e=n-d
            values=zip(*(row(d,e,i)[1:] for i in range(1,d+1)))
            for x,v in enumerate(values,1):
                a,b=map(abs,v[:2])
                if max(a,b)!=max(map(abs,v)):
                    raise ArithmeticError((n,d,x,v))
                total+=1
                entries+=d-1
                wins+=b>a
                ties+=a==b
                if b>a and 4*abs(n*x-d*e)>=n:
                    exceptions.append((n,d,x))
    result=total,entries,wins,ties,exceptions
    if result!=(143301,5272500,1852,211,[(12,3,2)]):
        raise ArithmeticError(result)
    print(json.dumps(dict(triples=total,entries=entries,strict=wins,ties=ties,exceptions=exceptions)))
if __name__=='__main__':
    main()
