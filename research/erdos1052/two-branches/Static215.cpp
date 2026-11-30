#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <unordered_map>
using U=uint64_t;using W=__uint128_t;constexpr U unit=U(1)<<60,cut=U(1)<<51;
struct State{
 std::vector<U>fixed,ends,births,bound;U d,low,high,minq;
 std::array<U,65> tracks;std::array<U,2000>used;unsigned num=0;
 std::unordered_map<U,bool> memo;
 bool basic(U q){auto it=memo.find(q);if(it!=memo.end())return it->second;return memo[q]=raw(q);}
 bool raw(U q){
  if(q<minq||q%3!=1)return false;
  for(U p:fixed)if(q%p==0)return false;
  for(U p:{7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149})
   if(q%p==0){while(q%p==0)q/=p;return q==1;}
  // All genuine odd prime powers q satisfy 2^(q*(q-1))=1 mod q.
  // At small q the product fits in 64 bits.
  if(q<(U(1)<<32)){
   U a=2,r=1,e=q*(q-1);
   while(e){if(e&1)r=r*a%q;a=a*a%q;e>>=1;}return r==1;
  }
 U a=2,r=1;W e=W(q)*(q-1);while(e){if(e&1)r=W(r)*a%q;a=W(a)*a%q;e>>=1;}return r==1;
 }
 bool legal(U q){
  if(!basic(q)||std::gcd(q,d/std::gcd(q,d))>1)return false;
  for(unsigned i=0;i<num;i++)if(std::gcd(q,used[i])>1)return false;
  return true;
 }
 U next(U q){while(q<cut && !legal(q))q=2*q+1;return q;}
 static U tail(U q){return 2*unit/(q-1)+1;}
 void init(){
  for(unsigned j=3;j<=51;j+=2){U q=(U(1)<<j)-1;if(basic(q))births.push_back(q);}
  // The sum of log upper bounds for all births at j>=53
  // is below 8/2^53, including every descendant.
  bound.assign(births.size()+1,8*unit/(U(1)<<53)+1);
  for(int i=int(births.size())-1;i>=0;i--)bound[i]=bound[i+1]+tail(births[i]);
 }
 U resolution=0;
 std::vector<std::pair<U,U>> intervals;
 void record(U lo,U hi){intervals.push_back({lo,hi});if(intervals.size()>=1u<<26)std::abort();}
 bool dfs(unsigned n,unsigned b,U lo,U hi,unsigned depth){
  if(lo>high)return false;

  U upper=hi+bound[b],q=b<births.size()?births[b]:cut;int i=-1;
  for(unsigned j=0;j<n;j++){upper+=tail(tracks[j]);if(tracks[j]<q){q=tracks[j];i=j;}}
  if(upper<low)return false;
  if(q>=cut || depth>=1800 || upper-lo<=resolution){record(lo,upper);return false;}
  if(i<0){if(dfs(n,b+1,lo,hi,depth+1))return true;}
  else{tracks[i]=next(2*q+1);bool ok=dfs(n,b,lo,hi,depth+1);tracks[i]=q;if(ok)return true;}
  if(!legal(q))return false;
  U a=unit/q,h=a/q/2,c=a/q/q/3,f=a/q/q/q/4;
  U l=a-h+c-f>=2?a-h+c-f-2:0;
  if(l>high-lo)return false;
  used[num++]=q;
  U z=std::gcd(q,d)==1?next(2*q-1):U(1)<<62;
  unsigned idx=i<0?n:unsigned(i);tracks[idx]=z;
  bool ok=dfs(n+(i<0),b+(i<0),lo+l,hi+a-h+c+2,depth+1);
  num--;if(i>=0)tracks[i]=q;return ok;
 }
 bool run(){
  unsigned n=0;for(U x:ends)if(std::gcd(x,d)==1)tracks[n++]=next(2*x-1);
  tracks[n++]=next(2*d-1);return dfs(n,0,0,0,0);
 }
};
int main(int c,char**v){
 assert(c==3);std::ifstream f(v[1]);State s;U interior,upper,n,x;
 f>>interior>>s.low>>s.high>>s.minq>>upper>>n;while(n--){f>>x;s.fixed.push_back(x);}
 f>>n;while(n--){f>>x;s.ends.push_back(x);}s.init();
 s.d=215;s.resolution=std::stoull(v[2]);s.run();
 std::sort(s.intervals.begin(),s.intervals.end());U a=0,b=0;for(auto t:s.intervals){if(t.first>b+1){if(b)std::cout<<a<<" "<<b<<"\n";a=t.first;}b=std::max(b,t.second);}if(b)std::cout<<a<<" "<<b<<"\n";
 std::cerr<<s.intervals.size()<<" leaves\n";}
