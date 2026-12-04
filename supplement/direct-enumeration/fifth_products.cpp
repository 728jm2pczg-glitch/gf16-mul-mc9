// On a rank-three zero domain, try every possible first exceptional product.
// Use exterior coordinates to detect which subsequent products can enter the
// relative target. Dimensions never exceed 12 before the success condition.
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <stdexcept>
#include <algorithm>
using Word = unsigned __int128;
using U64 = uint64_t;
using std::vector;
int msb(Word x) {
    U64 hi = x >> 64;
    return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(U64(x));
}
struct Echelon {
    std::array<Word,128> p{}, witness{};
    Word reduce(Word x) const {
        for(int i=127;i>=0;--i) if ((x>>i)&1) x ^= p[i];
        return x;
    }
    // Zero signals independence; a nonzero result encodes a full relation.
    Word insert(Word x, Word w) {
        while(x) {
            int k=msb(x);
            if(!p[k]) {p[k]=x; witness[k]=w;return 0;}
            x^=p[k]; w^=witness[k];
        }
        return w;
    }
};
struct Pairs {
    vector<int> i,j;
    explicit Pairs(int n) {
        for(int a=0;a<n;++a)for(int b=a+1;b<n;++b){i.push_back(a);j.push_back(b);}
    }
    bool decomposable(U64 tensor,int n) const {
        if (!tensor) return true;
        int k=__builtin_ctzll(tensor);
        int a=i[k],b=j[k];
        int rows[12]={};
        while(tensor){
            int t=__builtin_ctzll(tensor);
            rows[i[t]]|=1<<j[t];rows[j[t]]|=1<<i[t];
            tensor&=tensor-1;
        }
        for(int r=0;r<n;++r) {
            int want=((rows[r]>>a)&1 ? rows[b]:0)^((rows[r]>>b)&1 ? rows[a]:0);
            if (rows[r]!=want)return false;
        }
        return true;
    }
};
vector<Word> new_directions(const vector<Word>& v,const vector<Word>& goals) {
    int n=v.size(), m=n-1;
    Pairs wedges(m);
    Echelon base;
    for(int i=0;i<n;i++) if(base.insert(v[i],Word(1)<<i)) throw std::logic_error("dependent base");
    Echelon tgt=base;
    vector<Word> extra;
    for(Word g:goals) if(!tgt.insert(g,Word(1)<<(n+extra.size())))extra.push_back(g);
    vector<Word> ker;
    int idx=n;
    for(size_t k=0;k<wedges.i.size();++k) {
        auto dep=base.insert(v[1+wedges.i[k]] & v[1+wedges.j[k]],Word(1)<<idx++);
        if(dep)ker.push_back(dep);
    }
    int split=idx;
    for(auto g:extra) {
        auto dep=base.insert(g,Word(1)<<idx++);
        if(dep)ker.push_back(dep);
    }
    if(ker.size()>24 || idx>127 || wedges.i.size()>63)throw std::logic_error("range");
    Word w=0;
    unsigned present=1;
    U64 wedgeMask=(U64(1)<<wedges.i.size())-1;
    for(unsigned i=1;i<(1u<<ker.size());++i) {
        w^=ker[__builtin_ctz(i)]; // Gray-order traversal
        const int cls=w>>split;
        if(!(present>>cls&1) && wedges.decomposable(U64(w>>n)&wedgeMask,m)) present|=1u<<cls;
    }
    vector<Word> ret;
    Echelon seen;
    for(int k=1;k<(1<<extra.size());++k)if((present>>k&1)&&!seen.insert(k,Word(1)<<k)) {
        Word g=0;for(size_t j=0;j<extra.size();++j)if((k>>j)&1)g^=extra[j];
        ret.push_back(g);
    }
    return ret;
}
std::array<int,4> investigate(const vector<Word>& a,const vector<Word>& goals) {
    if (!new_directions(a,goals).empty()) throw std::logic_error("expected initial closure rank zero");
    Echelon base;
    for(size_t i=0;i<a.size();++i)if(base.insert(a[i],Word(1)<<i))throw std::logic_error("affine rank");
    auto t=base;
    for(size_t i=0;i<3;++i)if(t.insert(goals[i],Word(1)<<(9+i)))throw std::logic_error("target rank");
    std::array<Word,256> linear{};
    for(int i=1;i<256;++i)linear[i]=linear[i&(i-1)]^a[1+__builtin_ctz(i)];
    std::set<Word> seen;
    std::array<int,4> hist{};
    for(int i=1;i<256;++i)for(int j=i+1;j<256;++j)if((i^j)>j) {
        Word h=base.reduce(linear[i]&linear[j]);
        if(!h || !seen.insert(h).second)continue;
        if(!t.reduce(h))throw std::logic_error("non-affine first product in target");
        vector<Word> v=a;v.push_back(h);
        while(v.size()<13) {
            auto extra=new_directions(v,goals);
            if(extra.empty())break;
            v.insert(v.end(),extra.begin(),extra.end());
        }
        ++hist.at(v.size()-10);
        if(v.size()==13)break;
    }
    return hist;
}
int main() {
    int id,points;
    while(std::cin>>id>>points) {
        vector<Word> a,g;
        for(int i=0;i<12;++i) {
            U64 hi,lo; if(!(std::cin>>hi>>lo))return 2;
            (i<9?a:g).push_back((Word(hi)<<64)|lo);
        }
        if(points!=81)return 3;
        auto hist=investigate(a,g);
        std::cout<<id;for(auto k:hist)std::cout<<" "<<k;std::cout<<std::endl;
    }
}
