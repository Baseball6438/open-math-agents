#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
#include <algorithm>
using U=uint64_t;using W=__uint128_t;
U power(U a,U e,U p){U v=1;while(e){if(e&1)v=W(v)*a%p;a=W(a)*a%p;e/=2;}return v;}
int main(int argc,char** argv){
 U lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10);
 std::vector<unsigned> primes;for(unsigned j=2;j<=131073;j++){bool ok=true;for(unsigned p:primes){if(p>j/p)break;if(j%p==0){ok=false;break;}}if(ok)primes.push_back(j);}
 constexpr U block=262144;std::vector<uint8_t> keep(block);std::vector<U> stripped(block);
 for(U base=lo;base<hi;base+=block){
  U count=std::min(block,hi-base);std::fill_n(keep.begin(),count,1);
  for(U j=0;j<count;j++)stripped[j]=base+j;
  for(U p:primes){
   if(p<=1511){for(U i=(p-base%p)%p;i<count;i+=p)if(stripped[i]){do{stripped[i]/=p;}while(stripped[i]%p==0);}}
   if(p<5)continue;if(p*p>12*(base+count)+1)break;
   // 12n+1 = p*t with p*t = 1 mod 12; p is its own inverse mod 12.
   U root=(p*(p%12)-1)/12,step=(root+p-base%p)%p;
   for(U i=step;i<count;i+=p)if(12*(base+i)+1!=p)keep[i]=0;
  }
  for(U i=0;i<count;i++)if(keep[i] && stripped[i]>1){U p=12*(base+i)+1;if(power(4,stripped[i],p)==p-1)std::fwrite(&p,sizeof(p),1,stdout);}
 }
}
