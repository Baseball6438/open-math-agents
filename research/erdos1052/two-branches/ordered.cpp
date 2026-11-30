#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using U=uint64_t;using W=__uint128_t;
int main(int argc,char**argv){
 if(argc!=4)return 1;
 U step=std::stoull(argv[1]),limit=std::stoull(argv[2]);std::string bits=argv[3];
 if(step>limit)return 0;
 U first=1+step*(step%3==1?1:2),jump=3*step;
 if(first>limit)return 0;
 U size=1+(limit-first)/jump;
 struct Filter{int p,start;};std::vector<Filter>pr;
 for(int p=2;p<1000;p++){
  bool prime=true;for(int t=2;t*t<=p;t++)if(p%t==0){prime=false;break;}
  if(!prime||jump%p==0)continue;
  for(int j=0;j<p;j++)if((first%p+(jump%p)*j)%p==0){pr.push_back({p,j});break;}
 }
 for(U i=0;i<size;i+=65536){
  U len=std::min<U>(65536,size-i);std::vector<char>a(len,1);
  for(auto f:pr){
   U j=(f.start+f.p-i%f.p)%f.p;
   for(;j<len;j+=f.p)if(first+jump*(i+j)!=U(f.p))a[j]=0;
  }
  for(U j=0;j<len;j++)if(a[j]){
   U n=first+jump*(i+j),r=1;
   for(char b:bits){r=W(r)*r%n;if(b=='1'){r+=r;if(r>=n)r-=n;}}
   if(r==n-1)std::cout<<n<<"\n";
  }
 }
}
