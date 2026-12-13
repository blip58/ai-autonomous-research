#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <string>
#include <cstdlib>
using U=uint32_t;
constexpr int N=21;
constexpr U lim=(1u<<N)-1;
const std::array<U,N> g{1713500,765776,763297,443169,1749443,451084,781971,1374804,132127,1543402,512839,352962,2065552,1509623,789736,530174,1719878,1652607,1605288,512087,471697};
std::vector<std::pair<std::string,std::vector<U>>> candidates;
U top(U x){return 31-__builtin_clz(x);}
int rank(std::vector<U> v){
 int r=0;
 for(int bit=N-1;bit>=0;--bit){
   auto p=std::find_if(v.begin()+r,v.end(),[&](U x){return x>>bit&1u;});
   if(p==v.end()) continue;
   std::iter_swap(v.begin()+r,p);
   for(size_t i=r+1;i<v.size();++i) if(v[i]>>bit&1u) v[i]^=v[r];
   ++r;
 }
 return r;
}
std::array<U,N> row{};
uint64_t accounted=0,nodes=0;
int maxNull=0;
void solve(U s,int sz,U todo,U diag,int r) {
 ++nodes;
 if(r>sz-7){accounted+=uint64_t(1)<<__builtin_popcount(todo);return;}
 if(!todo) {
   ++accounted; maxNull=std::max(maxNull,sz-r);
   std::string word(N,'Z');std::vector<U> basis,original;
   for(int j=0;j<N;++j) if(s>>j&1u){
      word[j]=diag>>j&1u?'Y':'X';original.push_back((g[j]&s)^(diag&(1u<<j)));
      if(!row[j]){
         U k=1u<<j;
         for(int i=j+1;i<N;++i) if(__builtin_parity(row[i]&k)) k^=1u<<i;
         basis.push_back(k);
      }
   }
   if(rank(original)!=r||int(basis.size())!=sz-r||rank(basis)!=sz-r) std::abort();
   for(U v:basis) for(U b:original) if(__builtin_parity(v&b)) std::abort();
   candidates.push_back({word,basis});return;
 }
 int j=top(todo);U b=1u<<j;U off=g[j]&s;
 for(U dj:{0u,b}){
   U reduced=off^dj;while(reduced&&row[top(reduced)]) reduced^=row[top(reduced)];
   if(!reduced){solve(s,sz,todo^b,diag^dj,r);continue;}
   int p=top(reduced);row[p]=reduced;
   solve(s,sz,todo^b,diag^dj,r+1);row[p]=0;
 }
}
int main(){
  for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(((g[i]>>j)&1u)!=((g[j]>>i)&1u)||(i==j&&((g[i]>>j)&1u))) return 2;
  for(U s=0;s<=lim;++s){
      int sz=__builtin_popcount(s);
      if(sz<7) accounted+=uint64_t(1)<<sz;
      else solve(s,sz,s,0,0);
  }
  uint64_t expected=1;for(int i=0;i<N;++i)expected*=3;
  if(accounted!=expected) return 3;
  std::sort(candidates.begin(),candidates.end());
  int spanning=0,restricted=0,mrestr=0;
  for(size_t i=0;i<candidates.size();++i)for(size_t j=i+1;j<candidates.size();++j)for(size_t k=j+1;k<candidates.size();++k){
    const auto &a=candidates[i],&b=candidates[j],&c=candidates[k];
    bool marked=false;
    for(int p=0;p<N;++p) if(a.first[p]!=b.first[p]&&a.first[p]!=c.first[p]&&b.first[p]!=c.first[p]) marked=true;
    auto vs=a.second;vs.insert(vs.end(),b.second.begin(),b.second.end());vs.insert(vs.end(),c.second.begin(),c.second.end());
    int rk=rank(vs);spanning+=(rk==N);restricted+=!marked;if(!marked)mrestr=std::max(mrestr,rk);
  }
  std::cout<<"accounted="<<accounted<<" visited="<<nodes<<" max_nullity="<<maxNull<<" candidates="<<candidates.size()<<" spanning="<<spanning<<" restricted="<<restricted<<" restricted_max_rank="<<mrestr<<"\n";
  for(auto &e:candidates) std::cout<<e.first<<"\n";
  return maxNull==7&&candidates.size()==40&&spanning>0&&mrestr<N?0:4;
}
