#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <gmp.h>
using U=__uint128_t;using L=uint64_t;
constexpr U W=U(1)<<112, cut=U(1)<<99;
struct Hash{size_t operator()(U a)const {return L(a)^L(a>>64)*0x9e3779b97f4a7c15ULL;}};
U parse(std::string t){U n=0;for(char c:t)n=n*10+c-'0';return n;}
U gcd(U x,U y){while(y){U z=x%y;x=y;y=z;}return x;}
struct Engine{
 U d,loTarget,hiTarget;std::vector<U> born,bound;std::array<U,64> tracks;std::array<U,2100>used;int num=0;
 std::unordered_map<U,bool,Hash> memo;mpz_t qz;
 Engine(){mpz_init(qz);}~Engine(){mpz_clear(qz);}
 bool basic(U q){
  if(q<5057||q%3!=1)return false;
  auto it=memo.find(q);if(it!=memo.end())return it->second;
  bool ok=true;for(int p:{3,5,7,19,31,223,607,3967})if(q%p==0)ok=false;
  if(ok){mpz_import(qz,1,-1,sizeof(q),0,0,&q);ok=mpz_probab_prime_p(qz,8)!=0 || mpz_perfect_power_p(qz);}
  return memo[q]=ok;
 }
 bool legal(U q){if(!basic(q)||gcd(q,d/gcd(q,d))!=1)return false;for(int j=0;j<num;j++)if(gcd(q,used[j])!=1)return false;return true;}
 U next(U q){while(q<cut&&!legal(q))q=2*q+1;return q;}
 U tail(U q){return 2*W/(q-1)+1;}
 void init(){for(int j=3;j<=99;j+=2){U q=(U(1)<<j)-1;if(basic(q))born.push_back(q);}
  bound.assign(born.size()+1,(8*W/(U(1)<<101))+1);
  for(int i=int(born.size())-1;i>=0;i--)bound[i]=bound[i+1]+tail(born[i]);}
 bool dfs(int n,int b,U lo,U hi,int depth){
  if(lo>hiTarget)return false;if(hi>=loTarget||depth>=1900)return true;
  U upper=hi+bound[b],q=b<(int)born.size()?born[b]:cut;int idx=-1;
  for(int i=0;i<n;i++){upper+=tail(tracks[i]);if(tracks[i]<q){idx=i;q=tracks[i];}}
  if(upper<loTarget)return false;if(q>=cut)return true;
  if(idx<0){if(dfs(n,b+1,lo,hi,depth+1))return true;}else{tracks[idx]=next(2*q+1);bool ok=dfs(n,b,lo,hi,depth+1);tracks[idx]=q;if(ok)return true;}
  if(!legal(q))return false;
  U a=W,log=0;for(int j=1;j<=11;j++){a/=q;if(j%2)log+=a/j;else log-=a/j;if(!a)break;}
  U diff=a/q/12+12;U l=log>diff?log-diff:0;
  if(lo+l>hiTarget)return false;
  used[num++]=q;int pos=idx<0?n:idx;
  tracks[pos]=gcd(q,d)==1?next(2*q-1):(U(1)<<125);
  bool ok=dfs(n+(idx<0),b+(idx<0),lo+l,hi+log+12,depth+1);
  if(idx>=0)tracks[idx]=q;num--;return ok;
 }
 bool run(){int n=0;for(U x:{607,223,3967})if(gcd(x,d)==1)tracks[n++]=next(2*x-1);tracks[n++]=next(2*d-1);return dfs(n,0,0,0,0);}
};
int main(int c,char**v){Engine s;s.loTarget=parse(v[1]);s.hiTarget=parse(v[2]);s.init();for(int i=3;i<c;i++){std::ifstream f(v[i]);L d;while(f>>d){s.d=d;if(s.memo.size()>1000000)s.memo.clear();if(s.run())std::cout<<d<<"\n";}}}
