import os,json,urllib.request as u
U=os.environ['MAKEFUN_ENV_URL']
ST=[[]for _ in range(32)];JM=[[]for _ in range(32)]
for s in range(32):
 r,c=s>>2,s&3;f=2*c+(r&1)
 for dr,df in((1,1),(1,-1),(-1,1),(-1,-1)):
  a,b=r+dr,f+df
  if 0<=a<8 and 0<=b<8:
   t=a*4+(b-(a&1))//2;ST[s].append((t,dr));d,e=r+2*dr,f+2*df
   if 0<=d<8 and 0<=e<8:JM[s].append((t,d*4+(e-(d&1))//2,dr))
PM=[r*5+(3 if 1<=c<=2 else 0)+(8 if r==0 else 0)for r in range(8)for c in range(4)]
PK=[10-(abs(2*c-3)+abs(2*r-7))for r in range(8)for c in range(4)]
CR=[0xF0000000,15]
def nm(s):
 r,c=s>>2,s&3;return chr(97+2*c+(r&1))+str(r+1)
def ap(B,sd,p,c):
 A=list(B);s,e=p[0],p[-1];i=sd*2;j=2-i
 if A[i]>>s&1:
  A[i]&=~(1<<s)
  if 1<<e&CR[sd]:A[i+1]|=1<<e
  else:A[i]|=1<<e
 else:A[i+1]&=~(1<<s);A[i+1]|=1<<e
 A[j]&=~c;A[j+1]&=~c;return tuple(A)
def J(B,sd,s,p,c,o):
 bm,bk,wm,wk=B;om,ok=(bm,bk) if sd==0 else (wm,wk);em,ek=(wm,wk) if sd==0 else (bm,bk);op=em|ek;ee=~(bm|bk|wm|wk);mn=om>>s&1;fw=1 if sd==0 else-1;f=0
 for v,l,d in JM[s]:
  if mn and d!=fw:continue
  if op>>v&1 and ee>>l&1:
   f=1
   if mn and 1<<l&CR[sd]:o.append((p+(l,),c|1<<v))
   else:J(ap(B,sd,(s,l),1<<v),sd,l,p+(l,),c|1<<v,o)
 if not f and len(p)>1:o.append((p,c))
def gn(B,sd):
 bm,bk,wm,wk=B;om,ok=(bm,bk) if sd==0 else (wm,wk);ee=~(bm|bk|wm|wk);fw=1 if sd==0 else-1;cp=[];q=om|ok
 while q:
  b=q&-q;s=b.bit_length()-1;q^=b;J(B,sd,s,(s,),0,cp)
 if cp:return cp
 st=[];q=om|ok
 while q:
  b=q&-q;s=b.bit_length()-1;q^=b;mn=om>>s&1
  for t,d in ST[s]:
   if mn and d!=fw:continue
   if ee>>t&1:st.append(((s,t),0))
 return st
def sm(m,T,mr,v):
 r=0
 while m:
  b=m&-m;s=b.bit_length()-1;m^=b;r+=v+T[31-s if mr else s]
 return r
def ev(B,sd):
 bm,bk,wm,wk=B;v=sm(bm,PM,0,100)+sm(bk,PK,0,175)-sm(wm,PM,1,100)-sm(wk,PK,1,175);return v if sd==0 else-v
T={};H=[0]*1024;K=[[0,0]for _ in range(128)];N=[0];BD=12000
class TO(Exception):pass
def om(ms,tt,pl):
 def sc(m):
  p,c=m;k=p[0]*32+p[-1];s=H[k]
  if tt is not None and k==tt:s+=1000000
  if c:s+=1000*c.bit_count()
  if k in K[pl]:s+=50000
  return s
 return sorted(ms,key=sc,reverse=True)
def S(B,sd,d,a,b,pl):
 N[0]+=1
 if N[0]>BD:raise TO
 ms=gn(B,sd)
 if not ms:return -10000+pl
 if d<=0:
  st=ev(B,sd)
  if st>=b:return b
  if st>a:a=st
  if ms[0][1]==0:return a
  for p,c in om(ms,None,pl):
   v=-S(ap(B,sd,p,c),1-sd,0,-b,-a,pl+1)
   if v>=b:return b
   if v>a:a=v
  return a
 k=B+(sd,);e=T.get(k);bm=None
 if e and e[0]>=d:
  if e[2]==0 or e[2]==1 and e[1]>=b or e[2]==2 and e[1]<=a:return e[1]
  bm=e[3]
 ms=om(ms,bm,pl);bt=-10**9;bn=ms[0];al=a;f=1
 for p,c in ms:
  if f:v=-S(ap(B,sd,p,c),1-sd,d-1,-b,-al,pl+1);f=0
  else:
   v=-S(ap(B,sd,p,c),1-sd,d-1,-al-1,-al,pl+1)
   if al<v<b:v=-S(ap(B,sd,p,c),1-sd,d-1,-b,-al,pl+1)
  if v>bt:bt=v;bn=(p,c)
  if v>al:al=v
  if al>=b:
   kk=p[0]*32+p[-1];H[kk]+=d*d;K[pl][1]=K[pl][0];K[pl][0]=kk;break
 T[k]=(d,bt,1 if bt>=b else 2 if bt<=a else 0,bn[0][0]*32+bn[0][-1])
 return bt
def rt(B,sd):
 N[0]=0;ms=gn(B,sd)
 if not ms:return None
 if len(ms)==1:return ms[0]
 bt=ms[0];ms=om(ms,None,0);d=1
 while d<=40:
  try:
   a=-10**9;b=10**9;bv=-10**9;bm=None
   for p,c in ms:
    v=-S(ap(B,sd,p,c),1-sd,d-1,-b,-a,1)
    if v>bv:bv=v;bm=(p,c)
    if v>a:a=v
   bt=bm;ms=[bm]+[m for m in ms if m!=bm];d+=1
  except TO:break
 return bt
def po(p,d):
 q=u.Request(U+p,data=json.dumps(d).encode(),headers={'Content-Type':'application/json'});return json.load(u.urlopen(q))
def pa(t):
 A=[0,0,0,0]
 for i,ch in enumerate(t):
  if ch!='.':A['bBwW'.index(ch)]|=1<<i
 return tuple(A)
def rs(g):
 try:return po('/resign',{'game':g['game']})
 except Exception:return None
g=po('/game',{})
while 1:
 s=g.get('status')
 if s=='done':break
 if s=='over':g=po('/game',{});continue
 if s!='your_move':break
 z=g['position'].split();B=pa(z[0]);sd=z[1]=='w';mv=rt(B,sd)
 if mv is None:
  g=rs(g)
  if g is None:break
  continue
 p,c=mv;mv=''.join(nm(s) for s in p);lm=g.get('legal_moves') or []
 if lm and mv not in lm:mv=lm[0]
 try:g=po('/move',{'game':g['game'],'move':mv})
 except Exception:
  g=rs(g)
  if g is None:break
