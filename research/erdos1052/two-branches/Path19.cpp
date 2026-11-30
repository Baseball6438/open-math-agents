#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>
#include <string>
using U=uint64_t;using W=__uint128_t;
constexpr U unit=U(1)<<60,cut=U(1)<<51;
struct Scan {
 std::vector<U> starts,ends;
 void read(const char* name){std::ifstream in(name);U a,b;while(in>>a>>b){if(!ends.empty() && a<=ends.back()+1) ends.back()=std::max(ends.back(),b);else{starts.push_back(a);ends.push_back(b);}}if(ends.empty())std::abort();}
 bool overlaps(U lo,U hi)const{auto it=std::lower_bound(ends.begin(),ends.end(),lo);return it!=ends.end()&&starts[it-ends.begin()]<=hi;}
 bool legal(U x)const{
  if(x%3!=1)return false;
  for(unsigned p:{3,5,7,19,31,223,607,3967})if(x%p==0)return false;
  for(unsigned p:{17,19,23,29,37,41,47,53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149}){
   if(x%p==0){do{x/=p;}while(x%p==0);return x==1;}
  }
  U a=2,r=1;W e=W(x)*(x-1);while(e){if(e&1)r=W(r)*a%x;a=W(a)*a%x;e>>=1;}return r==1;
 }
 bool viable(U x,U lo,U hi)const{
  if(overlaps(lo,hi))return true;
  while(overlaps(lo,hi+2*unit/(x-1)+1)){
   if(x>=cut)return true;
   U a=unit/x,b=a/x/2,c=a/x/x/3,f=a/x/x/x/4;
   U l=a-b+c-f>=2?a-b+c-f-2:0, h=a-b+c+2;
   if(overlaps(lo+l,hi+h+unit/(x-1)+1) && legal(x) && viable(2*x-1,lo+l,hi+h))return true;
   x=2*x+1;
  }
  return false;
 }
};
int main(int argc,char**argv){
 Scan a,b,c;a.read("ngap12");b.read("ngap17");c.read("ngap24");
 U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);
 for(U d=lo|1;d<hi;d+=2){
  if(d%3==0||d%5==0||d%7==0||d%19==0||d%31==0)continue;
  if(d<4096 || (d<(1<<17)?a:(d<(1<<24)?b:c)).viable(2*d-1,0,0))std::cout<<d<<"\n";
 }
}