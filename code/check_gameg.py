import sys
N=int(sys.argv[1])
divs=[[] for _ in range(N+1)]
for d in range(2,N//2+1):
    for m in range(2*d,N+1,d): divs[m].append(d)
L=[False]*(N+1)
for n in range(1,N+1):
    win=False
    for d in divs[n]:
        if n-d>=1 and L[n-d]: win=True;break
        if n-2*d>=1 and L[n-2*d]: win=True;break
    L[n]=not win
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def LG(n):
    r=n%6
    if r==1: return True
    if r==5: return isprime(n)
    if r==4:
        if n in (4,16): return False
        if isprime(n//2) and (n//2)%6==5: return False
        return True
    if n in (2,3,8,18): return True
    m=n;a=0
    while m%3==0: m//=3;a+=1
    return m==1 and a>=4 and a%2==0
bad=[n for n in range(1,N+1) if L[n]!=LG(n)]
print("mismatches",len(bad),bad[:10])
print("L:",",".join(str(n) for n in range(1,120) if L[n]))
print("W:",",".join(str(n) for n in range(1,80) if not L[n]))
print("share",sum(L[1:])/N)
