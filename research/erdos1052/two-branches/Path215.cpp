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
  for(unsigned p:{5,7,11,13,31,43,61})if(x%p==0)return false;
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
int main(int argc,char** argv){
 if(argc<2)return 1;
 Scan low,high;low.read("gap24");high.read("gap27");
 std::vector<U> zs;U z,p;std::ifstream in("cofactors");while(in>>z)zs.push_back(z);
 constexpr U limit=(U(1)<<34)+1;
 for(int i=1;i<argc;i++){auto f=std::fopen(argv[i],"rb");if(!f)std::abort();while(std::fread(&p,sizeof(p),1,f)){
  for(U k:zs){if(k>limit/p)break;U e=k*p;
   if(e%5==0 || e%43==0 || e%3!=1)continue;
   if(e<(U(1)<<24) || (e<(U(1)<<27)?low:high).viable(2*e-1,0,0))std::printf("%llu\n",(unsigned long long)e);
  }
 }std::fclose(f);}
}
