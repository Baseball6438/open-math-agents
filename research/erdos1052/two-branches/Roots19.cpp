#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <vector>
#include <algorithm>
using U=uint64_t;using V=__uint128_t;
int main(int c,char**v){
 int h=std::stoi(v[1]);U cap=U(1)<<h;
 // p = 65536*(1+3*i)+1 comprises all p == 1 (mod 65536), 2 (mod 3).
 U first=65537,step=196608;constexpr U block=1<<18;
 std::vector<int> primes;for(int p=5;p<8000;p+=2){bool ok=p%3;for(int g:primes){if(g*g>p)break;if(p%g==0){ok=false;break;}}if(ok)primes.push_back(p);}
 std::vector<int>offs;
 for(int p:primes){int i=0;while((first+step*i)%p)++i;offs.push_back(i);}
 for(U left=0;first+step*left<=cap;left+=block){
  std::vector<bool>ok(block,true);
  for(size_t n=0;n<primes.size();n++){int i=offs[n],p=primes[n];for(;i<(int)block;i+=p)ok[i]=false;offs[n]=i-block;}
  for(U i=0;i<block;i++)if(ok[i]){
   U p=first+step*(left+i);if(p>cap)break;U r=2;
   for(int j=0;j<14;j++)r=V(r)*r%p;
   for(int k=14;k+2<=__builtin_ctzll(p-1);k++){
    if(r==p-1)std::cout<<k<<" "<<p<<"\n";
    r=V(r)*r%p;
   }
  }
 }
}
