import os,json,urllib.request as u
bc=int.bit_count
ST=[[]for _ in range(32)];JM=[[]for _ in range(32)]
for s in range(32):
 r,c=s>>2,s&3;f=2*c+(r&1)
 for dr in(1,-1):
  for df in(1,-1):
   a,b=r+dr,f+df
   if 0<=a<8 and 0<=b<8:
    t=a*4+b//2;ST[s]+=[(t,dr)];d,e=r+2*dr,f+2*df
    if 0<=d<8 and 0<=e<8:JM[s]+=[(t,d*4+e//2,dr)]
KC=[0,2,3,1,1,3,2,0];PM=[];PK=[];PB=[0]*32;PW=[0]*32;PV=[0,0,0,3,6,10,16,0]
for s in range(32):
 r,c=s>>2,s&3;v=[0,0,2,4,7,11,16,0][r]
 v+=3*(1<r<6 and 0<c<3)
 v-=c%3==0 and(r+c)%2==0
 if r==0:v+=8*(c&1)+4*(c==2)
 PM.append(v);PK.append(3*(KC[(r&1)*4+c]+min(r,7-r))-6);f=2*c+(r&1)
 for q in range(32):
  a,b=q>>2,q&3;g=2*b+(a&1)
  if-2<g-f<2:
   if a>r:PB[s]|=1<<q
   if a<r:PW[s]|=1<<q
CR=[15<<28,15]
def ap(B,sd,p,c):
 A=list(B);s,e=p[0],p[-1];i=sd*2
 if A[i]>>s&1:A[i]^=1<<s;A[i+1 if 1<<e&CR[sd]else i]|=1<<e
 else:A[i+1]^=1<<s;A[i+1]|=1<<e
 A[2-i]&=~c;A[3-i]&=~c;return tuple(A)
def J(B,sd,s,p,c,o):
 om,ok=B[sd*2],B[sd*2+1];op=B[2-sd*2]|B[3-sd*2];ee=~(B[0]|B[1]|B[2]|B[3]);mn=om>>s&1;fw=1-2*sd;f=0
 for v,l,d in JM[s]:
  if mn and d!=fw:continue
  if op>>v&1 and ee>>l&1:
   f=1
   if mn and 1<<l&CR[sd]:o.append((p+(l,),c|1<<v))
   else:J(ap(B,sd,(s,l),1<<v),sd,l,p+(l,),c|1<<v,o)
 if len(p)>1>f:o.append((p,c))
def gn(B,sd):
 om,ok=B[sd*2],B[sd*2+1];ee=~(B[0]|B[1]|B[2]|B[3]);fw=1-2*sd;cp=[];st=[];q=om|ok
 while q:
  b=q&-q;s=b.bit_length()-1;q^=b;J(B,sd,s,(s,),0,cp);mn=om>>s&1
  st+=[((s,t),0)for t,d in ST[s]if not(mn and d!=fw)and ee>>t&1]
 return cp or st
def sm(m,T,mr):
 r=0
 while m:
  b=m&-m;s=b.bit_length()-1;m^=b;r+=T[31-s if mr else s]
 return r
def ps(m,e,T):
 r=0
 while m:
  b=m&-m;s=b.bit_length()-1;m^=b
  if not e&T[s]:r+=PV[s>>2]
 return r
def ev(B,sd):
 bm,bk,wm,wk=B;m=100*(bc(bm)-bc(wm))+130*(bc(bk)-bc(wk));p=sm(bm,PM,0)+sm(bk,PK,0)-sm(wm,PM,1)-sm(wk,PK,1);v=m+p+int(m*(24-bc(bm|bk|wm|wk))/96)+ps(bm,wm,PB)-ps(wm,bm,PW);return v*(1-2*sd)
T={};H=[0]*1024;K=[[0,0]for _ in range(128)];N=[0];BD=15000
class TO(Exception):pass
def om(ms,tt,pl,ek):
 def sc(m):
  p,c=m;k=p[0]*32+p[-1];s=H[k]
  if k==tt:s+=1000000
  s+=1000*bc(c)+200*bc(c&ek)
  s+=50000*(k in K[pl])
  return s
 return sorted(ms,key=sc,reverse=True)
def S(B,sd,d,a,b,pl):
 N[0]+=1
 if N[0]>BD:raise TO
 ms=gn(B,sd)
 if not ms:return pl-10000
 ek=B[3-sd*2]
 if d<=0:
  st=ev(B,sd)
  if st>=b:return b
  a=max(a,st)
  if not ms[0][1]:return a
  for p,c in om(ms,None,pl,ek):
   v=-S(ap(B,sd,p,c),1-sd,0,-b,-a,pl+1)
   if v>=b:return b
   a=max(a,v)
  return a
 k=B+(sd,);e=T.get(k);bm=None
 if e and e[0]>=d:
  if not e[2]or e[2]==1 and e[1]>=b or e[2]==2 and e[1]<=a:return e[1]
  bm=e[3]
 ms=om(ms,bm,pl,ek);bt=-10**9;bn=ms[0];al=a
 for i,(p,c) in enumerate(ms):
  nb=ap(B,sd,p,c);rd=d-1-(d>=3 and i>=4 and c==0 and not(1<<p[-1]&CR[sd]))
  if i==0:v=-S(nb,1-sd,rd,-b,-al,pl+1)
  else:
   v=-S(nb,1-sd,rd,-al-1,-al,pl+1)
   if al<v<b:v=-S(nb,1-sd,d-1,-b,-al,pl+1)
  if v>bt:bt=v;bn=(p,c)
  al=max(al,v)
  if al>=b:
   kk=p[0]*32+p[-1];H[kk]+=d**2;K[pl][:]=kk,K[pl][0];break
 T[k]=(d,bt,(bt>=b)+2*(bt<=a),bn[0][0]*32+bn[0][-1])
 return bt
def rt(B,sd):
 N[0]=0;ms=gn(B,sd)
 if not ms:return
 if len(ms)<2:return ms[0]
 bt=ms[0];ms=om(ms,None,0,B[3-sd*2]);d=1
 while d<41:
  try:
   a=bv=-10**9;b=-a;bm=None
   for p,c in ms:
    v=-S(ap(B,sd,p,c),1-sd,d-1,-b,-a,1)
    if v>bv:bv=v;bm=(p,c)
    a=max(a,v)
   bt=bm;ms.remove(bm);ms.insert(0,bm);d+=1
  except TO:break
 return bt
def po(p,d):
 return json.load(u.urlopen(u.Request(os.environ['MAKEFUN_ENV_URL']+p,data=json.dumps(d).encode())))
def rs(g):
 try:return po('/resign',{'game':g['game']})
 except:return
g=po('/game',{})
while 1:
 s=g.get('status')
 if s=='over':g=po('/game',{});continue
 if s!='your_move':break
 z=g['position'].split();A=[sum(1<<i for i,ch in enumerate(z[0])if ch==k)for k in'bBwW']
 B=tuple(A);sd=z[1]=='w';mv=rt(B,sd)
 if mv is None:
  g=rs(g)
  if not g:break
  continue
 p,c=mv;mv=''.join(chr(97+2*(x&3)+(x>>2&1))+str(x//4+1)for x in p);lm=g.get('legal_moves')or[]
 if lm and mv not in lm:mv=lm[0]
 try:g=po('/move',{'game':g['game'],'move':mv})
 except:
  g=rs(g)
  if not g:break
