import math,random
B=105
pr=[]
sieve=[True]*(B+1)
for i in range(2,B+1):
 if sieve[i]:
  pr.append(i)
  for j in range(i*i,B+1,i): sieve[j]=False
sf=[]
for q in range(1,B+1):
 x=q; ok=True; pm=[]
 for p in pr:
  if p*p>x:break
  if x%p==0:
   x//=p;pm.append(p)
   if x%p==0:ok=False;break
 if x>1:pm.append(x)
 if ok:sf.append((q,pm))
def phi(q):
 z=q
 for p in dict.fromkeys([p for qq,ps in sf if qq==q for p in ps]): z=z//p*(p-1)
 return z
def mob(q):
 for qq,ps in sf:
  if qq==q:return -1 if len(ps)%2 else 1
 return 0
ph={q:phi(q) for q,_ in sf}; ms={q:mob(q) for q,_ in sf}
def ram(q,n):
 g=math.gcd(q,n)
 # squarefree formula c=mu(q/g)*phi(q)/phi(q/g)
 qg=q//g
 return ms[qg]*ph[q]//ph[qg]
def G(n):return sum(ram(q,n)/(ph[q]**2) for q in ph)
smallpr=[]
for i in range(2,1000):
 if all(i%j for j in range(2,int(i**.5)+1)):smallpr.append(i)
def Sapprox(n):
 v=2*0.6601618158468696
 for p in smallpr:
  if n%p==0 and p>2:v*= (p-1)/(p-2)
 return v
mx=(-9,None);mn=(9,None)
for n in [random.randrange(13*2**58,4*10**18)//2*2 for _ in range(5000)]:
 d=G(n)-Sapprox(n)
 if d>mx[0]:mx=(d,n)
 if d<mn[0]:mn=(d,n)
print('random max/min',mx,mn)
# targeted avoid small divisors; include only 2
m=2
for p in smallpr:m*=p
for typ in ['coprime','highly']:
 vals=[]
 for _ in range(1000):
  n=random.randrange(10**6,10**10)*2
  if typ=='coprime':
   while math.gcd(n,m)!=2:n+=2
  else:
   n=2
   for p in random.sample(pr[1:],min(5,len(pr)-1)):n*=p
  vals.append((G(n)-Sapprox(n),n))
 print(typ,max(vals),min(vals))
